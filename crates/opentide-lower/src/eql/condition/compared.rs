//! Comparisons of a side with a number, a text or a truth.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::computed::{
    asked_sign, asks_beside, carried_so, concluded_answer, concludes, is_computed,
    lemma_beside_computed, lemma_kinds_boxed, script_answer,
};
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is, lemma_some_of, one_of_them};
#[cfg(verus_keep_ghost)]
use super::doubles::{equal_asked, is_followed, is_parted, one_zero, order_asked};
#[cfg(verus_keep_ghost)]
use super::kinds::is_sound;
use super::kinds::{Kind, Over, as_indexed, is_above_zero, is_large, reads_minus_zero, unsigned};
#[cfg(verus_keep_ghost)]
use super::listed::lemma_pair;
#[cfg(verus_keep_ghost)]
use super::nulls::{constant_answer, field_name, lacking, one_names, sign_of, some_lack};
use super::nulls::{has_named_run, is_copied, reads_places_only};
#[cfg(verus_keep_ghost)]
use super::planned::lemma_scaled_none;
use super::planned::texts_in_order;
#[cfg(verus_keep_ghost)]
use super::planned::{
    holds_in, lemma_compare_answer, lemma_literals_values, lemma_numbers, lemma_units,
    order_of_numbers, order_of_units,
};
#[cfg(verus_keep_ghost)]
use super::script::sign_value;
use super::script::{Number, signed};
#[cfg(verus_keep_ghost)]
use super::script::{all_optional, views, went_on};
#[cfg(verus_keep_ghost)]
use super::script::{columns_of, keeps_sound};
#[cfg(verus_keep_ghost)]
use super::shape::{
    any_mapped, is_sure, lemma_anywhere_names, lemma_more, lemma_names, lemma_no_field,
    lemma_null_written, lemma_planned_null, lemma_sure_mapped, lemma_unmapped, null_before,
};
use super::shape::{is_negated, written};
use super::{
    Cond, Lower, Nulls, fields_in, has_null, holds_of, is_condition, is_field, is_minus_zero,
    is_null, is_remainder, literal_of, mirrored, nulls_in, numbers_in_order, reads_a_field,
    reads_a_sure_field, truth, without_plus,
};
#[cfg(verus_keep_ghost)]
use super::{asked_of, renamed, truth_of};
#[cfg(verus_keep_ghost)]
use crate::eql::admits;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::only_places;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    another_in_a_list, anywhere, boxed_run, field_kind, indexed_as, is_order,
    is_text_of_minus_zero, is_twice, mapped_in, named_beside_null, number_kind, of_condition,
    of_index, of_values, order_of, past_whole, planned_null, scaled_field, text_of_sign, twice_box,
    unordered, unplussed, unsure_constant,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{has_null as nulls_within, is_condition as is_truth};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{are_picks, literal_in, names_a_field, needed, reads, type_in};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{
    Asked, asked, column_of, is_mapped, kind as column_kind, open_name, read_as, value_of,
};
#[cfg(verus_keep_ghost)]
use crate::eql::value::of_a_kind;
use crate::eql::value::{Literal, Reading, java_double};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
use crate::index::{Order, Val, equal, ordered, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    Stands, Written, all_stand, beside, compared, is_beside, is_literal, is_one, is_ranged, itself,
    op_of, stands,
};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, plainly, says};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_literal_tells, true_when};
#[cfg(verus_keep_ghost)]
use crate::told::{second, there, worth};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Calc, Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as MeansValue;
#[cfg(verus_keep_ghost)]
use std::cmp::Ordering;
use vstd::prelude::*;

/// Whether both types are known and only one is of numbers, of texts or of
/// truth values. A field whose type nobody gave may be of any.
#[verus_spec(r => ensures r == meaning::conditions::of_other_kinds(a, b))]
const fn of_other_kinds(a: Ty, b: Ty) -> bool {
    !matches!(a, Ty::Unknown)
        && !matches!(b, Ty::Unknown)
        && !matches!(
            (a, b),
            (
                Ty::Int | Ty::Long | Ty::Double,
                Ty::Int | Ty::Long | Ty::Double
            ) | (Ty::Text, Ty::Text)
                | (Ty::Bool, Ty::Bool)
        )
}

/// Whether a computed constant may be no value, or another one than a script
/// computes: at `indexOf`, and at a number of 2^24 or more.
#[verus_spec(r =>
    ensures
        r == anywhere(*node, unsure_constant()),
    decreases node,
)]
fn is_unsure(node: &Expr) -> bool {
    match &node.says {
        Says::Call { name, .. } => {
            if name.as_str() == "indexOf" {
                return true;
            }
        }
        Says::Number(raw) => {
            let large = match written(raw) {
                Some(Literal::Int(n)) => n >= 16_777_216 || n <= -16_777_216,
                Some(Literal::Real(x, _)) => {
                    x.to_bits() % 0x8000_0000_0000_0000 >= 0x4170_0000_0000_0000
                }
                _ => false,
            };
            if large {
                return true;
            }
        }
        _ => {}
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            !unsure_constant()(*node),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], unsure_constant()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if is_unsure(parts[n]) {
            proof! { assert(anywhere(parts_of(*node)[n as int], unsure_constant())); }
            return true;
        }
        n += 1;
    }
    false
}

/// The text that a side is, where the query writes all that it is made of: a text, or
/// `concat` and `string` of texts and whole numbers.
fn folded_text(node: &Expr) -> Option<String> {
    if let Some(Literal::Text(text)) = literal_of(node) {
        return Some(text);
    }
    let Says::Call { name, args, .. } = &node.says else {
        return None;
    };
    if name != "concat" && !(name == "string" && args.len() == 1) {
        return None;
    }
    let mut all = String::new();
    for arg in args {
        match fold_number(arg) {
            Some(Folded::Whole(n)) => all.push_str(&n.to_string()),
            Some(Folded::Real(_)) => return None,
            None => all.push_str(&folded_text(arg)?),
        }
    }
    Some(all)
}

/// Whether a literal is a text with a character of U+E000 or above, where Java's order of
/// texts and the order of code points may differ.
fn is_high_text(literal: &Literal) -> bool {
    matches!(literal, Literal::Text(text) if text.chars().any(|c| c >= '\u{E000}'))
}

/// Whether the signs before a side turn it: an odd number of minuses.
fn turns(node: &Expr) -> bool {
    match &node.says {
        Says::Signed { minus, of } => *minus != turns(of),
        _ => false,
    }
}

/// Whether the query writes a text with a character of U+E000 or above anywhere in it.
// unproved(no-promise): it is a test of the query's own text, and the meaning boxes by the
// value that the query computes, which this over-approximates
#[verus_verify(external_body)]
fn has_high_text(node: &Expr) -> bool {
    if let Says::Text(text) = &node.says
        && text.chars().any(|c| c >= '\u{E000}')
    {
        return true;
    }
    node.parts().into_iter().any(has_high_text)
}

/// What a number the query computes of numbers it writes is, where that is known: `+`, `-`
/// and `*` of numbers, `/` of a number that is not whole by one that is not 0, the signs
/// before them, and `length` of a text that is known, as Java computes them.
fn folded(node: &Expr) -> Option<Literal> {
    let number = fold_number(node)?;
    Some(match number {
        Folded::Whole(n) => Literal::Int(n),
        Folded::Real(x) => Literal::Real(x, java_double(x)),
    })
}

#[derive(Clone, Copy)]
enum Folded {
    Whole(i64),
    Real(f64),
}

impl Folded {
    #[expect(
        clippy::cast_precision_loss,
        reason = "Java widens a long in the same way"
    )]
    fn real(self) -> f64 {
        match self {
            Self::Whole(n) => n as f64,
            Self::Real(x) => x,
        }
    }
}

fn fold_number(node: &Expr) -> Option<Folded> {
    const SMALL: u64 = 1 << 24;
    let made = match &node.says {
        Says::Signed { minus, of } => {
            let inner = fold_number(of)?;
            match (minus, inner) {
                (false, inner) => inner,
                (true, Folded::Whole(n)) => Folded::Whole(n.checked_neg()?),
                (true, Folded::Real(x)) => Folded::Real(-x),
            }
        }
        Says::Math(first, rest) => {
            let mut all = fold_number(first)?;
            for (calc, next) in rest {
                let next = fold_number(next)?;
                all = match (calc, all, next) {
                    (Calc::Add, Folded::Whole(a), Folded::Whole(b)) => {
                        Folded::Whole(a.checked_add(b)?)
                    }
                    (Calc::Subtract, Folded::Whole(a), Folded::Whole(b)) => {
                        Folded::Whole(a.checked_sub(b)?)
                    }
                    (Calc::Multiply, Folded::Whole(a), Folded::Whole(b)) => {
                        Folded::Whole(a.checked_mul(b)?)
                    }
                    (Calc::Add, a, b) => Folded::Real(a.real() + b.real()),
                    (Calc::Subtract, a, b) => Folded::Real(a.real() - b.real()),
                    (Calc::Multiply, a, b) => Folded::Real(a.real() * b.real()),
                    (Calc::Divide, a, b)
                        if !(matches!(a, Folded::Whole(_)) && matches!(b, Folded::Whole(_)))
                            && b.real() != 0.0 =>
                    {
                        Folded::Real(a.real() / b.real())
                    }
                    _ => return None,
                };
            }
            all
        }
        Says::Call { name, args, .. } if name == "length" && args.len() == 1 => {
            let text = folded_text(&args[0])?;
            Folded::Whole(i64::try_from(text.encode_utf16().count()).ok()?)
        }
        _ => match literal_of(node)? {
            Literal::Int(n) => Folded::Whole(n),
            Literal::Real(x, _) => Folded::Real(x),
            _ => return None,
        },
    };
    match made {
        Folded::Whole(n) if n.unsigned_abs() >= SMALL => None,
        Folded::Real(x) if !x.is_finite() => None,
        made => Some(made),
    }
}

/// Whether it is a field with a name. One reached by a place (`args[0]`) is what a script
/// computes to the meaning, and Elasticsearch refuses it.
const fn is_named(node: &Expr) -> bool {
    matches!(node.says, Says::Field { .. })
}

/// Whether only the index says what a field is beside such a reading, which where the
/// type is known may be said of an event that has no value of it too.
#[verus_spec(r => ensures r == is_asked(*of, ordering))]
const fn is_only_asked(of: &Reading, ordering: bool) -> bool {
    match of {
        Reading::Unread => true,
        Reading::Moment(_) => !ordering,
        Reading::Network(_) | Reading::Version => ordering,
        _ => false,
    }
}

/// The optional field whose mapping is asked first, where only the index says what it
/// is beside one of the readings.
#[verus_spec(r =>
    requires
        left.says is Field,
    ensures
        r matches Some(name) ==> (left.says matches Says::Field { name: own, optional } && optional
            && name@ == own@),
        r is None ==> (left.says matches Says::Field { optional, .. } && (!optional || forall|i: int|
            0 <= i < readings@.len() ==> !is_asked(#[trigger] readings@[i], ordering))),
)]
fn asked_where_mapped(left: &Expr, readings: &[Reading], ordering: bool) -> Option<String> {
    let Says::Field {
        name,
        optional: true,
    } = &left.says
    else {
        return None;
    };
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= readings@.len(),
            left.says matches Says::Field { name: own, optional } && optional && own@ == name@,
            forall|i: int| 0 <= i < n ==> !is_asked(#[trigger] readings@[i], ordering),
        decreases readings@.len() - n,
    ))]
    while n < readings.len() {
        if is_only_asked(&readings[n], ordering) {
            return Some(name.clone());
        }
        n += 1;
    }
    None
}

/// The order of `<`, `<=`, `>` or `>=`.
#[verus_spec(r =>
    ensures
        is_order(sign) ==> r == order_of(sign),
)]
const fn order(sign: Sign) -> Order {
    match sign {
        Sign::Lt => Order::Lt,
        Sign::Le => Order::Le,
        Sign::Gt => Order::Gt,
        _ => Order::Ge,
    }
}

#[verus_verify]
impl Lower<'_> {
    #[verus_spec(r =>
        with Ghost(holder): Ghost<Expr>
        requires
            is_smaller_than(*left, holder),
            is_smaller_than(*right, holder),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                node.says matches Says::Compare(l, s, o) && *l == *left && s == sign && *o == *right
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
        decreases holder, 1nat,
    )]
    pub(super) fn comparison(&mut self, left: &Expr, sign: Sign, right: &Expr) -> Cond {
        // `5 < n` is `n > 5`.
        if reads_a_field(right) && !reads_a_field(left) {
            proof_with! { Ghost(holder) }
            let r = self.sided(right, mirrored(sign), left);
            proof! { lemma_as_written(*old(self), r, *left, sign, *right, *right, meaning::conditions::mirrored(sign), *left); }
            r
        } else {
            proof_with! { Ghost(holder) }
            let r = self.sided(left, sign, right);
            proof! { lemma_as_written(*old(self), r, *left, sign, *right, *left, sign, *right); }
            r
        }
    }

    /// The same with the field on the left, where one side alone reads one.
    #[verus_spec(r =>
        with Ghost(holder): Ghost<Expr>
        requires
            is_smaller_than(*left, holder),
            is_smaller_than(*right, holder),
            names_a_field(*right) ==> names_a_field(*left),
        ensures
            followed(*old(self), *final(self)),
            sides(*old(self), r, *left, sign, *right),
        decreases holder, 0nat,
    )]
    fn sided(&mut self, left: &Expr, sign: Sign, right: &Expr) -> Cond {
        if reads_a_field(right) {
            // Elasticsearch refuses a comparison of two fields.
            let r = self.not_followed(left, right, sign);
            proof! { lemma_sided_box(*old(self), r, *left, sign, *right); }
            return r;
        }
        proof! {
            lemma_planned_null(*left);
            lemma_planned_null(*right);
            lemma_null_written(*right);
        }
        // A function of `null` may give `null` or a value: a box says which.
        let null = is_null(right);
        if !null && has_null(right) {
            let r = self.not_followed(left, right, sign);
            proof! { lemma_sided_box(*old(self), r, *left, sign, *right); }
            return r;
        }
        if is_condition(left) {
            let r = self.condition_beside(left, sign, right);
            proof! { lemma_sided_condition(*old(self), r, *left, sign, *right); }
            return r;
        }
        if is_condition(right) {
            let r = self.condition_beside(right, mirrored(sign), left);
            proof! { lemma_sided_turned(*old(self), r, *left, sign, *right); }
            return r;
        }
        let r = self.two_values(left, sign, right, null);
        proof! { lemma_sided_values(*old(self), r, *left, sign, *right); }
        r
    }

    /// The same of two values.
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            !is_truth(*right),
            !names_a_field(*right),
            null == planned_null(*right),
            meaning::conditions::has_null(*right) ==> planned_null(*right),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn two_values(&mut self, left: &Expr, sign: Sign, right: &Expr, null: bool) -> Cond {
        proof! {
            lemma_planned_null(*left);
            lemma_planned_null(*right);
            lemma_null_written(*right);
        }
        let literal = if null {
            Some(Literal::Null)
        } else {
            literal_of(right)
        };
        let ordering = !matches!(sign, Sign::Eq | Sign::Ne);
        proof! { assert(ordering == is_order(sign)); }
        if let (Some(a), Some(b)) = (literal_of(left), &literal) {
            if let Some(order) = numbers_in_order(&a, b) {
                let is = Predicate::literal(truth(holds_of(sign, order)));
                proof_decl! { let ghost last = is; }
                let r = Cond::sure(is);
                proof! {
                    assert(truth_of(false) == Truth::False && truth_of(true) == Truth::True);
                    assert forall|w: World, at: Scope| #[trigger] true_when(w, r.holds, at, holds_in(sign, order)) by {
                        lemma_is(w, last, at, holds_in(sign, order));
                    }
                }
                proof! { lemma_numbers_answer(*old(self), r, *left, sign, *right, order); }
                return r;
            }
            // Two texts are in Java's order, by UTF-16 units.
            if let (true, Literal::Text(x), Literal::Text(y)) = (ordering, &a, b) {
                let order = texts_in_order(x, y);
                let is = Predicate::literal(truth(holds_of(sign, order)));
                proof_decl! { let ghost last = is; }
                let r = Cond::sure(is);
                proof! {
                    assert(truth_of(false) == Truth::False && truth_of(true) == Truth::True);
                    assert forall|w: World, at: Scope| #[trigger] true_when(w, r.holds, at, holds_in(sign, order)) by {
                        lemma_is(w, last, at, holds_in(sign, order));
                    }
                    lemma_texts_answer(*old(self), r, *left, sign, *right, x@, y@, order);
                }
                return r;
            }
            // A text and a number are in no order, and are not unequal either.
            if !a.is_like(b) && !matches!(&a, Literal::Null) && !matches!(b, Literal::Null) {
                self.unasked(left);
                self.unasked(right);
                let r = Cond::none();
                proof! { lemma_unlike_answer(*old(self), r, *left, sign, *right); }
                return r;
            }
        }
        // What is `null` without a field is in no order, and a remainder of
        // `null` is false of a field an index has: the planner solves neither.
        if ordering && is_null(left) {
            if !reads_a_field(left) {
                self.unasked(right);
                let r = Cond::none();
                proof! { lemma_unordered_answer(*old(self), r, *left, sign, *right); }
                return r;
            }
            if is_remainder(left) {
                self.unasked(right);
                proof_decl! { let ghost mid = *self; }
                let r = self.never_ordered(left);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies answers(w, r, at, falsely(q, *left)) by {
                        assert(mid.fits(q, w, at));
                    }
                }
                proof! { lemma_unordered_answer(*old(self), r, *left, sign, *right); }
                return r;
            }
        }
        if matches!(literal, Some(Literal::Null)) {
            // An order of arithmetic with `null`, or with an optional field
            // beside another, is not followed.
            if ordering && !matches!(nulls_in(left), Nulls::None) {
                let r = self.not_followed(left, right, sign);
                proof! { lemma_values_box(*old(self), r, *left, sign, *right); }
                return r;
            }
            proof! { assert(!unordered(*left, sign)); }
            // A division that may fail, whatever it is compared with: a box.
            if self.has_risky_division(left) {
                let r = self.not_followed(left, right, sign);
                proof! { lemma_risky_box(*old(self), r, *left, sign, *right); }
                return r;
            }
            proof! { lemma_followable_null(*old(self), *left, sign, *right); }
            return self.with_null(left, sign, right);
        }
        proof! { assert(!unordered(*left, sign)); }
        let nulls = nulls_in(left);
        match &nulls {
            Nulls::Literal => {
                let r = self.not_followed(left, right, sign);
                proof! { lemma_values_box(*old(self), r, *left, sign, *right); }
                return r;
            }
            // An optional field beside another, where no index has it: the planner solves
            // it for the other field, and what comes of that is not followed.
            Nulls::Field(_) => {
                proof! {
                    lemma_two_read(*left);
                    assert(!null);
                    assert(!planned_null(*right));
                }
                let r = self.not_followed(left, right, sign);
                proof! { lemma_values_box(*old(self), r, *left, sign, *right); }
                return r;
            }
            Nulls::None => {}
        }
        // What reads a `scaled_float` is a box: the index rounds the number beside it to
        // its scaling factor, and a script reads the value so rounded.
        if self.reads_scaled(left) || self.reads_scaled(right) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert(!null);
                assert(!planned_null(*right));
                lemma_scaled_box(*old(self), r, *left, sign, *right);
            }
            return r;
        }
        // Another `==` may make a list of it.
        if !ordering
            && reads_a_field(left)
            && self.merged.is_repeated(without_plus(left))
            && self.is_another_in_a_list(left, right)
        {
            let r = self.not_followed(left, right, sign);
            proof! { lemma_twice_answer(*old(self), r, *left, sign, *right); }
            return r;
        }
        proof! {
            assert(!null);
            assert(!planned_null(*right));
            lemma_followable(*old(self), *left, sign, *right);
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies !anywhere(*left, scaled_field(q)) by {
                assert(self.fits(q, w, at));
            }
        }
        self.compared(left, right, sign, literal)
    }

    #[verus_spec(r =>
        requires
            !is_truth(*left),
            !nulls_within(*right),
            literal is Some <==> literal_in(*right) is Some,
            literal matches Some(l) ==> literal_in(*right) == Some(l.means()) && is_sound(l),
            followable(*old(self), *left, sign, *right),
            !unordered(*left, sign),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !anywhere(*left, scaled_field(q)),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    pub(super) fn compared(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Option<Literal>,
    ) -> Cond {
        match literal {
            Some(literal) if self.asks_index(left, sign, &literal) => {
                proof_decl! { let ghost written = literal.means(); }
                let r = self.of_field(left, right, sign, literal);
                proof! { lemma_field_values_answer(*old(self), r, *left, sign, *right, written); }
                r
            }
            literal => self.beside_value(left, right, sign, literal),
        }
    }

    /// Whether the index is asked of a field, and of a literal that is not
    /// rounded, nor a text read as a `double`. Of an optional field, which no
    /// index may have, it is `==` or `!=` of what the index reads as a value.
    #[verus_spec(r =>
        ensures
            r ==> left.says is Field && !(literal.means() is Null) && !is_minus_zero_written(
                literal.means(),
            ),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                r && self.fits(q, w, at) ==> read_plainly(number_kind(q, *left), literal.means())
                    && askable(q, *left, sign, literal.means()),
    )]
    fn asks_index(&self, left: &Expr, sign: Sign, literal: &Literal) -> bool {
        let Says::Field { name, optional } = &left.says else {
            return false;
        };
        if matches!(literal, Literal::Null) || is_minus_zero(literal) {
            return false;
        }
        // Whether such a text is -0.0, 0 or itself is what the mapping of the field says.
        if matches!(self.kind(left), Kind::Unknown) && reads_minus_zero(literal) {
            return false;
        }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies number_kind(q, *left) == field_kind(
                    q,
                    name@,
                    type_in(q, *left),
                ) && type_in(q, *left) == column_kind(read_as(q.renamed, name@), q.ecs) by {
                lemma_field_kind(q, *left);
                reveal_with_fuel(type_in, 2);
            }
        }
        if *optional {
            if !matches!(sign, Sign::Eq | Sign::Ne) {
                return false;
            }
            match self.ty(self.stands_for(name)) {
                Ty::Unknown | Ty::Text => {}
                Ty::Int | Ty::Long | Ty::Double => {
                    if matches!(literal, Literal::Text(_)) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        match self.kind(left) {
            Kind::Float => false,
            Kind::Double => !matches!(literal, Literal::Text(_)),
            _ => true,
        }
    }

    /// Some value of the field meets the literal, and `!=` when none is equal.
    #[verus_spec(r =>
        requires
            left.says is Field,
            !(literal.means() is Null),
            !is_minus_zero_written(literal.means()),
            is_sound(literal),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> read_plainly(number_kind(q, *left), literal.means())
                    && askable(q, *left, sign, literal.means()),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    Some(found(q, *left, sign, literal.means())),
                ),
    )]
    fn of_field(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        let kind = self.kind(left);
        proof_decl! { let ghost written = literal.means(); }
        let literal = as_indexed(kind, literal);
        proof_decl! { let ghost held = literal.means(); }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies kind.means() == field_kind(
                    q,
                    field_name(*left),
                    type_in(q, *left),
                ) && !(held is Null) && !is_minus_zero_written(held) && read_plainly(
                    kind.means(),
                    written,
                ) by {
                lemma_field_kind(q, *left);
                lemma_indexed(kind.means(), written, type_in(q, *left));
            }
        }
        self.start(false);
        proof_decl! { let ghost start = *self; }
        let of = self.value(left);
        let readings = self.readings(&of, &literal);
        proof_decl! { let ghost read = *self; }
        if matches!(sign, Sign::Eq | Sign::Ne) {
            let is = equal(&of, &literal, readings);
            proof_decl! { let ghost last = is; }
            let is = self.answered(is, false);
            proof_decl! { let ghost was = is; }
            let r = Self::turned(is, matches!(sign, Sign::Ne));
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w,
                        r,
                        at,
                        Some(found(q, *left, sign, written)),
                    ) by {
                    assert(start.fits(q, w, at));
                    let (name, ty) = (field_name(*left), type_in(q, *left));
                    let v = value_of(q, name);
                    assert(worth(w, of.term, at, v));
                    lemma_converted(q, name, ty, v, sign, written);
                    let is_so = is_literal(
                        q.env,
                        q.own,
                        v,
                        ty,
                        itself(written),
                        meaning::conditions::readings(q, name, ty, written),
                    );
                    assert(all_stand(readings@, meaning::conditions::readings(q, name, ty, written)));
                    assert(true_when(w, last, at, is_so));
                    assert(answers(w, was, at, Some(is_so)));
                    lemma_of_index(q, name, ty, sign, written);
                }
            }
            return r;
        }
        let version = self.unknown("version", None);
        let is = ordered(&of, order(sign), &literal, readings, &version);
        proof_decl! { let ghost last = is; }
        let found_one = self.answered(is, true);
        proof_decl! { let ghost was = found_one; }
        proof! { assert(one_names(seq![left, right])); }
        let r = self.of_constants(found_one, &[left, right], false);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(
                    w,
                    r,
                    at,
                    Some(found(q, *left, sign, written)),
                ) by {
                assert(start.fits(q, w, at));
                assert(read.fits(q, w, at));
                assert(askable(q, *left, sign, written));
                lemma_field_read(start, read, *left);
                let (name, ty) = (field_name(*left), type_in(q, *left));
                let v = value_of(q, name);
                assert(worth(w, of.term, at, v));
                lemma_converted(q, name, ty, v, sign, written);
                let is_so = is_ranged(
                    q.env,
                    q.own,
                    MeansValue::Time(q.now),
                    v,
                    ty,
                    order_of(sign),
                    itself(written),
                    meaning::conditions::readings(q, name, ty, written),
                    second(q.env, open_name("version"@)),
                );
                assert(all_stand(readings@, meaning::conditions::readings(q, name, ty, written)));
                assert(true_when(w, last, at, is_so));
                assert(answers(w, was, at, Some(is_so)));
                lemma_of_index(q, name, ty, sign, written);
            }
        }
        r
    }

    /// The same of any other side, and of a computed constant: the index is
    /// asked of a field, else a script computes each value.
    // unproved(pending #5241): what is proved over it rests on this contract
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            !nulls_within(*right),
            literal is Some <==> literal_in(*right) is Some,
            literal matches Some(l) ==> literal_in(*right) == Some(l.means()) && is_sound(l),
            followable(*old(self), *left, sign, *right),
            !unordered(*left, sign),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !anywhere(*left, scaled_field(q)),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    fn beside_value(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Option<Literal>,
    ) -> Cond {
        // A minus goes over to a text, which Elasticsearch fails the search at: a box.
        if is_negated(left) && matches!(literal, Some(Literal::Text(_) | Literal::Bool(_))) {
            return self.not_followed(left, right, sign);
        }
        // What is a constant where no index has the optional places that it reads.
        if reads_places_only(left)
            || !reads_a_field(left) && literal_of(left).is_none() && has_named_run(left)
        {
            return self.not_followed(left, right, sign);
        }
        // `string()` of a field that holds texts is the field, for Elasticsearch.
        if !is_field(unsigned(left))
            && is_copied(left)
            && matches!(
                literal_of(right),
                Some(Literal::Int(_) | Literal::Real(..) | Literal::Bool(_))
            )
        {
            return self.not_followed(left, right, sign);
        }
        // A field whose type nobody gave beside minus zero, which its mapping decides, also
        // after a sign has gone over to the number, and also of what the query computes: a
        // box of this comparison, whatever sign the field stands under.
        if self.is_minus_zero_unknown(left, right, literal.as_ref()) {
            return self.not_followed(left, right, sign);
        }
        // What a factor that goes over leaves unsaid, and a number of 2^53 or more beside
        // what a script computes, which Elasticsearch may compare as doubles. Nothing goes
        // over from a side that reads no field: Elasticsearch works it out before.
        let reads = reads_a_field(left);
        if let Some(number @ (Literal::Int(_) | Literal::Real(..))) = &literal
            && literal_of(left).is_none()
            && if reads {
                self.is_unsaid(left, right, number)
            } else {
                is_large(number)
            }
        {
            return self.not_followed(left, right, sign);
        }
        // A sign before what reads a field goes over to the literal.
        if let Says::Signed { minus, of } = &left.says
            && reads_a_field(of)
        {
            if !minus {
                return self.compared(of, right, sign, literal);
            }
            if let Some(literal) = literal.as_ref().and_then(Literal::negative) {
                return self.compared(of, right, mirrored(sign), Some(literal));
            }
        }
        if reads {
            match self.taken_over(left, sign, right, literal.as_ref()) {
                Some(Over::Compared(of, sign, to)) => {
                    return self.compared(of, right, sign, Some(to));
                }
                Some(Over::Unsaid) => return self.not_followed(left, right, sign),
                None => {}
            }
        }
        let Some(literal) = literal else {
            // Beside a field the index is asked, and the number the query computes is the
            // one it writes: which zero it is goes over with the sign. A script's side is
            // not followed in that. A text goes over only beside a field whose type nobody
            // gave: its mapping says what `n == concat("1")` finds, as of a literal.
            let folded = if !is_field(unsigned(left)) || self.is_product_beside(left, sign, right) {
                None
            } else if self.kind(unsigned(left)) == Kind::Unknown {
                folded(right).or_else(|| folded_text(right).map(Literal::Text))
            } else {
                folded(right)
            };
            return self.beside_constant(left, right, sign, folded);
        };
        // A script and the planner order texts by UTF-16 units, and the index by code
        // points: they differ where a character past U+FFFF stands against one of
        // U+E000 and above, which the module cannot order, so it is a box.
        if !matches!(sign, Sign::Eq | Sign::Ne)
            && !is_named(unsigned(left))
            && (is_high_text(&literal) || (!reads_a_field(left) && has_high_text(left)))
        {
            return self.not_followed(left, right, sign);
        }
        if is_named(left) {
            if is_minus_zero(&literal) && self.kind(left) == Kind::Unknown {
                return self.not_followed(left, right, sign);
            }
            return self.beside_field(left, right, sign, literal);
        }
        self.beside_computed(left, right, sign, literal)
    }

    /// A field beside any literal but `null`, as the index has it: also a text beside a
    /// `double`, a number that a `float` rounds, minus zero, and an optional field in an
    /// order. Of one that no index has, `==` is false, `!=` is true and an order has no
    /// answer.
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
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn beside_field(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        let kind = self.kind(left);
        proof_decl! { let ghost written = literal.means(); }
        let literal = as_indexed(kind, literal);
        proof_decl! { let ghost held = literal.means(); }
        // Beside a `float` a number just below 0 is -0.0.
        let minus = is_minus_zero(&literal);
        let literal = if minus {
            Literal::Real(0.0, "0.0".to_owned())
        } else {
            literal
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies held == indexed_as(
                    field_kind(q, field_name(*left), type_in(q, *left)),
                    written,
                ) && !(held is Null) && (minus ==> type_in(q, *left) is Double) by {
                lemma_field_kind(q, *left);
                lemma_held(q, field_name(*left), type_in(q, *left), written);
            }
        }
        self.start(false);
        proof_decl! { let ghost start = *self; }
        let of = self.value(left);
        proof_decl! { let ghost term = of.term; }
        let readings = self.readings(&of, &literal);
        proof_decl! { let ghost (read, made) = (*self, readings@); }
        let ordering = !matches!(sign, Sign::Eq | Sign::Ne);
        // What only the index says is not asked where no index has the field.
        let name = asked_where_mapped(left, &readings, ordering);
        proof_decl! { let ghost named = name; }
        if !ordering {
            let is = if minus {
                self.never(left)
            } else {
                equal(&of, &literal, readings)
            };
            proof_decl! { let ghost (last, asker) = (is, *self); }
            let is = self.where_mapped(name, is);
            proof_decl! { let ghost all = is; }
            let is = self.answered(is, false);
            proof_decl! { let ghost was = is; }
            let r = Self::turned(is, matches!(sign, Sign::Ne));
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w,
                        r,
                        at,
                        field_answer(q, *left, sign, written),
                    ) by {
                    assert(start.fits(q, w, at));
                    assert(read.fits(q, w, at) && asker.fits(q, w, at));
                    let (field, ty) = (field_name(*left), type_in(q, *left));
                    let v = value_of(q, field);
                    let ss = beside(literal.means(), ty);
                    assert(worth(w, term, at, v));
                    let is_so = !minus && is_literal(q.env, q.own, v, ty, itself(held), ss);
                    assert(true_when(w, last, at, is_so));
                    lemma_mapped_first(q, *left, named);
                    let both = (named is None || mapped_in(q, *left)) && is_so;
                    assert(true_when(w, all, at, both));
                    if named is None && !mapped_in(q, *left) && !minus {
                        lemma_nothing_said(q.env, q.own, MeansValue::Time(q.now), v, ty, order_of(sign), itself(held), made, ss, false, second(q.env, open_name("version"@)));
                    }
                    lemma_field_is(q, *left, sign, written);
                    assert(both == (mapped_in(q, *left) && is_so));
                    assert(answers(w, was, at, Some(both)));
                }
            }
            return r;
        }
        let order = match (minus, sign) {
            (false, _) => order(sign),
            (true, Sign::Lt | Sign::Le) => Order::Lt,
            (true, _) => Order::Ge,
        };
        let version = self.unknown("version", None);
        let is = ordered(&of, order, &literal, readings, &version);
        proof_decl! { let ghost (last, asker) = (is, *self); }
        let is = self.where_mapped(name, is);
        proof_decl! { let ghost all = is; }
        let found_one = self.answered(is, true);
        proof_decl! { let ghost was = found_one; }
        proof! { assert(one_names(seq![left, right])); }
        let r = self.of_constants(found_one, &[left, right], false);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(
                    w,
                    r,
                    at,
                    field_answer(q, *left, sign, written),
                ) by {
                assert(start.fits(q, w, at));
                assert(read.fits(q, w, at) && asker.fits(q, w, at));
                let (field, ty) = (field_name(*left), type_in(q, *left));
                let v = value_of(q, field);
                let ss = beside(literal.means(), ty);
                let as_version = second(q.env, open_name("version"@));
                assert(worth(w, term, at, v));
                let is_so = is_ranged(q.env, q.own, MeansValue::Time(q.now), v, ty, order, itself(literal.means()), ss, as_version);
                assert(true_when(w, last, at, is_so));
                lemma_mapped_first(q, *left, named);
                let both = (named is None || mapped_in(q, *left)) && is_so;
                assert(true_when(w, all, at, both));
                if named is None && !mapped_in(q, *left) {
                    lemma_nothing_said(q.env, q.own, MeansValue::Time(q.now), v, ty, order, itself(literal.means()), made, ss, true, as_version);
                }
                if minus {
                    assert(ss =~= seq![Stands::Value(MeansValue::Real(0u64))]);
                    assert(is_beside(q.env, q.own, MeansValue::Time(q.now), v, ty, order, itself(literal.means()), ss[0]) == compared(q.env, q.own, op_of(order), v, MeansValue::Real(0u64)));
                }
                lemma_field_is(q, *left, sign, written);
                lemma_field_reads(start, read, *left, q);
                assert(answers(w, was, at, if mapped_in(q, *left) { Some(is_so) } else { None }));
            }
        }
        r
    }

    /// What holds of a field, and only where an index has it where it is named here.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope, holds: bool|
                #![trigger self.fits(q, w, at), true_when(w, is, at, holds)]
                self.fits(q, w, at) && true_when(w, is, at, holds) ==> true_when(
                    w,
                    r,
                    at,
                    (name matches Some(field) ==> any_mapped(q, seq![field])) && holds,
                ),
    )]
    fn where_mapped(&self, name: Option<String>, is: Predicate) -> Predicate {
        let Some(name) = name else {
            return is;
        };
        proof_decl! { let ghost last = is; }
        let names = [name];
        let has = self.mapped(&names);
        proof_decl! { let ghost first = has; }
        let r = Predicate::all(vec![has, is]);
        proof! {
            assert(names@ =~= seq![name]);
            assert forall|q: Asked, w: World, at: Scope, holds: bool|
                #![trigger self.fits(q, w, at), true_when(w, last, at, holds)]
                self.fits(q, w, at) && true_when(w, last, at, holds) implies true_when(
                    w,
                    r,
                    at,
                    any_mapped(q, seq![name]) && holds,
                ) by {
                lemma_pair(w, r, seq![first, last], at, any_mapped(q, seq![name]), holds);
            }
        }
        r
    }

    /// What a script computes beside a literal, whatever stood before it settled.
    #[verus_spec(r =>
        requires
            is_sound(literal),
            !(literal.means() is Null),
            is_computed(*left, literal.means()),
            is_followed(itself(literal.means())),
            literal_in(*right) matches Some(w) && !(w is Null),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    script_answer(q, old(self).asking, *left, sign, literal.means()),
                ),
    )]
    fn beside_computed(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        proof_decl! { let ghost (written, v) = (literal.means(), itself(literal.means())); }
        let minus = is_minus_zero(&literal);
        let literal = if minus {
            Literal::Real(0.0, "0.0".to_owned())
        } else {
            literal
        };
        proof! {
            assert(itself(literal.means()) == one_zero(v));
        }
        self.start(true);
        self.reads.signs = literal.is_zero();
        proof_decl! { let ghost start = *self; }
        let Number {
            val: of,
            sign: zeros,
        } = self.number(left);
        proof_decl! { let ghost (read, term, carried) = (*self, of.term, zeros); }
        // Of what is computed and of a literal of another type, neither `==`
        // nor `!=` is true.
        if !reads_a_field(left) && literal_of(left).is_none() && of_other_kinds(of.ty, literal.ty())
        {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w,
                        r,
                        at,
                        Some(meaning::asked(q, text_of_sign(sign), old(self).asking)),
                    ) by {
                    assert(start.fits(q, w, at));
                    assert(read.fits(q, w, at));
                }
                lemma_kinds_boxed(*old(self), start, r, *left, sign, written, of.ty, carried is Some);
            }
            return r;
        }
        let holds = self.literal_beside(left, &of, zeros, sign, &literal, minus);
        proof_decl! { let ghost (last, asker) = (holds, *self); }
        let r = self.concluded(left, right, sign, holds);
        proof! {
            lemma_beside_computed(*old(self), start, read, asker, *left, sign, written, of.ty, term, carried, last, r);
        }
        r
    }

    /// Whether a computed value stands to a literal as `==` or an order says.
    #[verus_spec(r =>
        requires
            plainly(of.term.formal()),
            !(literal.means() is Null),
            itself(literal.means()) != MeansValue::Real(0x8000_0000_0000_0000u64),
            minus ==> itself(literal.means()) == MeansValue::Real(0u64),
        ensures
            followed(*old(self), *final(self)),
            final(self).reads == old(self).reads,
            old(self).reads.script is Some ==> asks_beside(
                r,
                of.term,
                zeros,
                asked_sign(sign),
                if minus { MeansValue::Real(0x8000_0000_0000_0000u64) } else { itself(literal.means()) },
            ),
    )]
    fn literal_beside(
        &mut self,
        left: &Expr,
        of: &Val,
        zeros: Option<Term>,
        sign: Sign,
        literal: &Literal,
        minus: bool,
    ) -> Predicate {
        let readings = self.readings(of, literal);
        if matches!(sign, Sign::Eq | Sign::Ne) {
            return self.equal_beside(left, of, zeros, literal, minus, readings);
        }
        proof_decl! { let ghost carried = zeros; }
        let r = self.placed_beside(of, zeros, sign, literal, minus, readings);
        proof! {
            if self.reads.script is Some {
                lemma_placed_asks(r, of.term, carried, sign, minus, itself(literal.means()));
            }
        }
        r
    }

    /// What a script answers that `holds` of what it goes through: an order has no answer
    /// where no index has a field of it, nor of a constant without a value.
    #[verus_spec(r =>
        requires
            old(self).reads.script is Some,
            literal_in(*right) matches Some(w) && !(w is Null),
        ensures
            followed(*old(self), *final(self)),
            concludes(*old(self), r, *left, sign, holds),
    )]
    fn concluded(&mut self, left: &Expr, right: &Expr, sign: Sign, holds: Predicate) -> Cond {
        proof_decl! { let ghost last = holds; }
        let found = self.answered(holds, false);
        proof_decl! { let ghost (was, asker) = (found, *self); }
        let equality = matches!(sign, Sign::Eq | Sign::Ne);
        let r = if equality {
            Self::turned(found, matches!(sign, Sign::Ne))
        } else if reads_a_field(left) {
            Cond {
                holds: found.holds,
                has: self.has_mapped(left),
                safe: true,
            }
        } else {
            self.of_constants(found, &[left, right], false)
        };
        proof! {
            let of = seq![left, right];
            lemma_literal_no_name(*right);
            assert(of[0] == left && of[1] == right);
            assert(!names_a_field(*left) ==> !one_names(of));
            assert forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, was.holds, at, t)]
                old(self).fits(q, w, at) && true_when(w, was.holds, at, t) && (
                    is_order(sign) && names_a_field(*left) && !mapped_in(q, *left) ==> !t) implies answers(
                    w, r, at, concluded_answer(q, *left, sign, t)) by {
                assert(asker.fits(q, w, at));
                assert(answers(w, was, at, Some(t)));
                if is_order(sign) && !names_a_field(*left) {
                    lemma_two_constants(q, left, right);
                    assert(answers(w, r, at, constant_answer(q, of, false, t)));
                }
            }
        }
        r
    }

    /// Whether a computed value is a literal, with the sign of a zero.
    #[verus_spec(r =>
        requires
            plainly(of.term.formal()),
            !(literal.means() is Null),
            itself(literal.means()) != MeansValue::Real(0x8000_0000_0000_0000u64),
            minus ==> itself(literal.means()) == MeansValue::Real(0u64),
        ensures
            followed(*old(self), *final(self)),
            final(self).reads == old(self).reads,
            old(self).reads.script is Some && all_stand(readings@, seq![Stands::Value(itself(literal.means()))])
                ==> asks_beside(r, of.term, zeros, Sign::Eq, if minus { MeansValue::Real(0x8000_0000_0000_0000u64) } else { itself(literal.means()) }),
    )]
    fn equal_beside(
        &mut self,
        left: &Expr,
        of: &Val,
        zeros: Option<Term>,
        literal: &Literal,
        minus: bool,
        readings: Vec<Reading>,
    ) -> Predicate {
        proof_decl! {
            let ghost (made, v) = (readings@, itself(literal.means()));
            let ghost ss = seq![Stands::Value(v)];
        }
        let is = equal(of, literal, readings);
        proof_decl! { let ghost first = is; }
        proof! {
            assert forall|w: World, at: Scope, x: MeansValue|
                #![trigger worth(w, of.term, at, x)]
                admits(w.module, w.env) && worth(w, of.term, at, x) && all_stand(made, ss) implies true_when(
                    w, first, at, compared(w.env, w.module.tokenizers, means::Op::Eq, x, v)) by {
                lemma_one_reading(w.env, w.module.tokenizers, MeansValue::Time(w.run.now), x, of.ty, Order::Lt, v, false);
            }
        }
        let Some(zeros) = zeros else {
            if minus {
                let r = self.never(left);
                proof! { lemma_equal_asks(r, of.term, None, minus, v); }
                return r;
            }
            proof! {
                if all_stand(made, ss) { lemma_equal_asks(is, of.term, None, minus, v); }
            }
            return is;
        };
        let under = signed(zeros, minus);
        proof_decl! { let ghost last = under; }
        let r = Predicate::all(vec![is, under]);
        proof! {
            if all_stand(made, ss) {
                assert forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
                    #![trigger worth(w, of.term, at, x), carried_so(w, Some(zeros), at, under)]
                    admits(w.module, w.env) && worth(w, of.term, at, x) && carried_so(w, Some(zeros), at, under)
                        implies true_when(w, r, at, equal_so(w, x, v, minus, under)) by {
                    let is_equal = compared(w.env, w.module.tokenizers, means::Op::Eq, x, v);
                    assert(true_when(w, first, at, is_equal));
                    assert(true_when(w, last, at, under->0 == minus));
                    lemma_pair(w, r, seq![first, last], at, is_equal, under->0 == minus);
                }
                lemma_equal_asks(r, of.term, Some(zeros), minus, v);
            }
        }
        r
    }

    /// Whether a computed value is before or after a literal. Java puts minus zero before
    /// zero, and a module takes them for one: where the literal is one of them and a sign is
    /// carried, a zero is before it or after it by its sign.
    #[verus_spec(r =>
        requires
            plainly(of.term.formal()),
            !(literal.means() is Null),
            is_order(sign),
            !minus ==> itself(literal.means()) != MeansValue::Real(0x8000_0000_0000_0000u64),
        ensures
            self.reads.script is Some ==> forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
                #![trigger worth(w, of.term, at, x), carried_so(w, zeros, at, under)]
                admits(w.module, w.env) && worth(w, of.term, at, x) && carried_so(w, zeros, at, under)
                    && all_stand(readings@, seq![Stands::Value(itself(literal.means()))]) ==> true_when(
                    w,
                    r,
                    at,
                    placed_so(w, x, itself(literal.means()), minus, under, sign),
                ),
    )]
    fn placed_beside(
        &self,
        of: &Val,
        zeros: Option<Term>,
        sign: Sign,
        literal: &Literal,
        minus: bool,
        readings: Vec<Reading>,
    ) -> Predicate {
        let version = self.unknown("version", None);
        let below = matches!(sign, Sign::Lt | Sign::Le);
        let parted = matches!(
            (sign, minus),
            (Sign::Lt | Sign::Ge, false) | (Sign::Le | Sign::Gt, true)
        );
        proof_decl! {
            let ghost made = readings@;
            let ghost v = itself(literal.means());
            let ghost ss = seq![Stands::Value(v)];
        }
        if !parted {
            let r = ordered(of, order(sign), literal, readings, &version);
            proof! { lemma_plain_order(*of, zeros, sign, v, minus, made, version.name(), r, order_of(sign)); }
            return r;
        }
        let Some(zeros) = zeros else {
            let order = if below { Order::Lt } else { Order::Ge };
            let r = ordered(of, order, literal, readings, &version);
            proof! { lemma_plain_order(*of, None, sign, v, minus, made, version.name(), r, order); }
            return r;
        };
        let strict = if below { Order::Lt } else { Order::Gt };
        let apart = ordered(of, strict, literal, readings, &version);
        let zero = equal(of, literal, self.readings(of, literal));
        proof_decl! {
            let ghost carried = zeros;
            let ghost first = apart;
            let ghost is_zero = zero;
        }
        let under = signed(zeros, below);
        proof_decl! { let ghost last = under; }
        let beside = Predicate::all(vec![zero, under]);
        proof_decl! { let ghost second_one = beside; }
        let r = Predicate::some_of(vec![apart, beside]);
        proof! {
            if self.reads.script is Some {
                assert forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
                    #![trigger worth(w, of.term, at, x), carried_so(w, Some(carried), at, under)]
                    admits(w.module, w.env) && worth(w, of.term, at, x) && carried_so(w, Some(carried), at, under)
                        && all_stand(made, ss) implies true_when(w, r, at, placed_so(w, x, v, minus, under, sign)) by {
                    let own = w.module.tokenizers;
                    let below_zero = under->0;
                    lemma_one_reading(w.env, own, MeansValue::Time(w.run.now), x, of.ty, strict, v, second(w.env, version.name()));
                    let is_apart = compared(w.env, own, op_of(strict), x, v);
                    let is_equal = compared(w.env, own, means::Op::Eq, x, v);
                    assert(true_when(w, first, at, is_apart));
                    assert(true_when(w, is_zero, at, is_equal));
                    assert(true_when(w, last, at, below_zero == below));
                    lemma_parted(w, at, x, v, minus, under, sign, strict, first, is_zero, last, second_one, r);
                }
            }
        }
        r
    }

    /// A condition beside what is no field. It is equal to `true`, `false` or
    /// `null` or it is not; what else is asked of it is a box, but an order with
    /// `null` of one that reads no field, which has no answer.
    #[verus_spec(r =>
        requires
            is_truth(*condition),
        ensures
            followed(*old(self), *final(self)),
            beside_condition(*old(self), r, *condition, sign, *other),
        decreases condition, 7nat,
    )]
    fn condition_beside(&mut self, condition: &Expr, sign: Sign, other: &Expr) -> Cond {
        let equality = matches!(sign, Sign::Eq | Sign::Ne);
        proof! { assert(equality == !is_order(sign)); }
        match literal_of(other) {
            Some(Literal::Null) if !equality => {
                if reads_a_field(condition) {
                    let r = self.not_followed(condition, other, sign);
                    proof! { lemma_condition_boxed(*old(self), r, *condition, sign, *other); }
                    r
                } else {
                    self.unasked(condition);
                    let r = Cond::none();
                    proof! { lemma_condition_unread(*old(self), r, *condition, sign, *other); }
                    r
                }
            }
            Some(literal) if equality => {
                let negate = matches!(sign, Sign::Ne);
                proof! { assert(sign_of(negate) == sign); }
                let r = self.against_truth(condition, &literal, negate);
                proof! {
                    lemma_literal_shape_of(*other);
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *condition, sign, *other))]
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                            implies answers(w, r, at, of_condition(q, whole, old(self).asking, *condition, sign, *other)) by {}
                }
                r
            }
            _ => {
                let r = self.not_followed(condition, other, sign);
                proof! { lemma_condition_boxed(*old(self), r, *condition, sign, *other); }
                r
            }
        }
    }

    /// Whether an index has a field that it names, where that is not known.
    #[verus_spec(r =>
        requires
            names_a_field(*of),
        ensures
            r is None ==> forall|q: Asked| #[trigger] mapped_in(q, *of),
            r matches Some(has) ==> forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> true_when(w, has, at, mapped_in(q, *of)),
    )]
    fn has_mapped(&self, of: &Expr) -> Option<Predicate> {
        proof! {
            if anywhere(*of, is_sure()) {
                assert forall|q: Asked| #[trigger] mapped_in(q, *of) by {
                    lemma_sure_mapped(q, *of);
                }
            }
        }
        if reads_a_sure_field(of) {
            None
        } else {
            let fields = fields_in(of);
            let mut names: Vec<String> = Vec::new();
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= fields@.len(),
                    names@.len() == n,
                    forall|i: int| 0 <= i < n ==> (#[trigger] names@[i])@ == fields@[i].0@,
                decreases fields@.len() - n,
            ))]
            while n < fields.len() {
                names.push(fields[n].0.clone());
                n += 1;
            }
            proof! {
                assert forall|q: Asked| mapped_in(q, *of) == #[trigger] any_mapped(q, names@) by {
                    lemma_unmapped(q, *of, fields@, names@);
                }
            }
            Some(self.mapped(names.as_slice()))
        }
    }

    /// False where an index has a field that it names, and no answer else.
    #[verus_spec(r =>
        requires
            names_a_field(*of),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(w, r, at, falsely(q, *of)),
    )]
    fn never_ordered(&mut self, of: &Expr) -> Cond {
        self.start(true);
        proof_decl! { let ghost start = *self; }
        // This notes each column that the event has.
        self.value(of);
        proof_decl! { let ghost read = *self; }
        let no = Predicate::literal(Truth::False);
        proof_decl! { let ghost last = no; }
        let holds = self.answered(no, false).holds;
        proof! {
            assert(truth_of(false) == Truth::False);
            assert forall|here: Scope, w: World| #[trigger] true_when(w, last, here, false) by {
                lemma_is(w, last, here, false);
            }
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, holds, at, false) by {
                assert(start.fits(q, w, at));
                lemma_never(start, read, *of, last, holds, q, w, at);
            }
        }
        let has = self.has_mapped(of);
        let r = Cond {
            holds,
            has,
            safe: true,
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, falsely(q, *of)) by {
                assert(self.fits(q, w, at));
            }
        }
        r
    }

    /// A comparison with what the query computes from literals.
    // unproved(pending #5241): it has no contract yet, that of `beside_value` stands for it
    fn beside_constant(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        fold: Option<Literal>,
    ) -> Cond {
        // Elasticsearch may plan another constant than the script computes.
        if is_unsure(right) {
            return self.not_followed(left, right, sign);
        }
        // The index reads it as a `float`, which rounds what a script computes from whole
        // numbers too (`f == 4096 * 4096 + 1` finds 16777216); and Elasticsearch takes a
        // sign over.
        let rounded = is_field(unsigned(left)) && self.kind(left) == Kind::Float;
        let turned = matches!(left.says, Says::Signed { minus: true, .. });
        let turned = turned && !is_above_zero(right, false);
        if rounded || (turned && fold.is_none() && self.kind(right) != Kind::Whole) {
            return self.not_followed(left, right, sign);
        }
        self.start(!is_field(left));
        self.reads.signs = true;
        let of = self.number(left);
        let to = self.number(right);
        // Elasticsearch reads what it has computed as a literal of the other
        // side's type, which a script does not.
        if of_other_kinds(of.val.ty, to.val.ty) {
            return self.not_followed(left, right, sign);
        }
        // A minus before a side beside a truth value or a computed text fails the search.
        if is_negated(left) && matches!(to.val.ty, Ty::Text | Ty::Bool) {
            return self.not_followed(left, right, sign);
        }
        // Texts a script computes are ordered by UTF-16 units, which the module cannot
        // do, beside a text with a character of U+E000 or above.
        if !matches!(sign, Sign::Eq | Sign::Ne)
            && matches!(to.val.ty, Ty::Text)
            && !is_field(unsigned(left))
            && (has_high_text(right) || (!reads_a_field(left) && has_high_text(left)))
        {
            return self.not_followed(left, right, sign);
        }
        // What the query computes from what it writes is known: it is that literal.
        if let Some(literal) = fold {
            return self.beside_folded(left, right, sign, literal);
        }
        // The mapping of a field whose type nobody gave says how the index reads a constant,
        // which the module is not told of one that is not known here: `s > 5 / 2` finds the
        // texts after "2".
        if is_field(unsigned(left)) && matches!(self.kind(unsigned(left)), Kind::Unknown) {
            return self.not_followed(left, right, sign);
        }
        // Which zero it is beside is not followed.
        if to.sign.is_some() || (of.sign.is_some() && !is_above_zero(right, false)) {
            return self.not_followed(left, right, sign);
        }
        if matches!(sign, Sign::Eq | Sign::Ne) {
            let is = test(of.val.term, Op::Eq(None), vec![to.val.term]);
            let is = self.answered(is, false);
            return Self::turned(is, sign == Sign::Ne);
        }
        let holds = test(of.val.term, order(sign).op(), vec![to.val.term]);
        let of = self.answered(holds, true);
        self.of_constants(of, &[left, right], false)
    }

    /// Whether a field whose type nobody gave stands beside minus zero, as it is written or
    /// computed, and after the signs before it have turned it.
    // unproved(no-promise): it reads the query's signs and numbers for a box that the meaning
    // names (`minus_zero_unknown`)
    #[verus_verify(external_body)]
    fn is_minus_zero_unknown(&self, left: &Expr, right: &Expr, literal: Option<&Literal>) -> bool {
        if !is_named(unsigned(left)) || self.kind(unsigned(left)) != Kind::Unknown {
            return false;
        }
        let number = match literal {
            Some(literal) => Some(literal.clone()),
            None => folded(right).or_else(|| folded_text(right).map(Literal::Text)),
        };
        if number.as_ref().is_some_and(reads_minus_zero) {
            return true;
        }
        let number = if turns(left) {
            number.and_then(|number| number.negative())
        } else {
            number
        };
        number.as_ref().is_some_and(is_minus_zero)
    }

    /// What the query computes from what it writes, beside the field, as that literal.
    // unproved(no-promise): it calls `beside_value` with a literal in the place of `right`
    #[verus_verify(external_body)]
    fn beside_folded(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        self.beside_value(left, right, sign, Some(literal))
    }

    /// Whether a factor of `left` may be taken over to the other side: Elasticsearch
    /// then solves for it, which a number it computes is not.
    // unproved(no-promise): it asks `taken_over` of a literal in the place of `right`
    #[verus_verify(external_body)]
    fn is_product_beside(&self, left: &Expr, sign: Sign, right: &Expr) -> bool {
        match folded(right) {
            Some(literal) => self
                .taken_over(unsigned(left), sign, right, Some(&literal))
                .is_some(),
            None => false,
        }
    }
}

verus! {

/// Whether a computed value is a literal, as the module asks it: `v` is the literal, 0 in the
/// place of a minus zero.
spec fn equal_so(w: World, x: MeansValue, v: MeansValue, minus: bool, under: Option<bool>) -> bool {
    equal_asked(
        compared(w.env, w.module.tokenizers, means::Op::Eq, x, v),
        under,
        if minus {
            MeansValue::Real(0x8000_0000_0000_0000u64)
        } else {
            v
        },
    )
}

/// A constant and a literal lack a value where the constant does.
proof fn lemma_two_constants(q: Asked, left: &Expr, right: &Expr)
    requires
        literal_in(*right) matches Some(w) && !(w is Null),
    ensures
        some_lack(q, seq![left, right]) == !there(meaning::conditions::constant(q, *left)),
{
    let of = seq![left, right];
    assert(of[0] == left && of[1] == right);
    assert(!lacking(q, of, 1));
    if !there(meaning::conditions::constant(q, *left)) {
        assert(lacking(q, of, 0));
    }
}

/// A test that says so of each value asks what is asked of a script.
proof fn lemma_equal_asks(r: Predicate, term: Term, zeros: Option<Term>, minus: bool, v: MeansValue)
    requires
        v != MeansValue::Real(0x8000_0000_0000_0000u64),
        minus ==> v == MeansValue::Real(0u64),
        forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
            #![trigger worth(w, term, at, x), carried_so(w, zeros, at, under)]
            admits(w.module, w.env) && worth(w, term, at, x) && carried_so(w, zeros, at, under)
                ==> true_when(w, r, at, equal_so(w, x, v, minus, under)),
    ensures
        asks_beside(
            r,
            term,
            zeros,
            Sign::Eq,
            if minus {
                MeansValue::Real(0x8000_0000_0000_0000u64)
            } else {
                v
            },
        ),
{
}

/// The same of an order.
proof fn lemma_placed_asks(
    r: Predicate,
    term: Term,
    zeros: Option<Term>,
    sign: Sign,
    minus: bool,
    v: MeansValue,
)
    requires
        is_order(sign),
        v != MeansValue::Real(0x8000_0000_0000_0000u64),
        minus ==> v == MeansValue::Real(0u64),
        forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
            #![trigger worth(w, term, at, x), carried_so(w, zeros, at, under)]
            admits(w.module, w.env) && worth(w, term, at, x) && carried_so(w, zeros, at, under)
                ==> true_when(w, r, at, placed_so(w, x, v, minus, under, sign)),
    ensures
        asks_beside(
            r,
            term,
            zeros,
            sign,
            if minus {
                MeansValue::Real(0x8000_0000_0000_0000u64)
            } else {
                v
            },
        ),
{
}

/// Whether a computed value is before or after a literal, as the module asks it: `v` is the
/// literal, 0 in the place of a minus zero.
spec fn placed_so(
    w: World,
    x: MeansValue,
    v: MeansValue,
    minus: bool,
    under: Option<bool>,
    sign: Sign,
) -> bool {
    order_asked(
        |op: means::Op| compared(w.env, w.module.tokenizers, op, x, v),
        under,
        sign,
        if minus {
            MeansValue::Real(0x8000_0000_0000_0000u64)
        } else {
            v
        },
    )
}

/// Beside one value an order and `==` are those of that value.
proof fn lemma_one_reading(
    e: Env,
    own: Map<Seq<char>, Seq<char>>,
    now: MeansValue,
    x: MeansValue,
    ty: Ty,
    order: Order,
    v: MeansValue,
    as_version: bool,
)
    ensures
        is_ranged(e, own, now, x, ty, order, v, seq![Stands::Value(v)], as_version) == compared(
            e,
            own,
            op_of(order),
            x,
            v,
        ),
        is_literal(e, own, x, ty, v, seq![Stands::Value(v)]) == compared(
            e,
            own,
            means::Op::Eq,
            x,
            v,
        ),
{
    let ss = seq![Stands::Value(v)];
    assert(ss[0] == Stands::Value(v));
    assert(is_beside(e, own, now, x, ty, order, v, ss[0]) == compared(e, own, op_of(order), x, v));
    assert(is_one(e, own, x, ty, v, ss[0]) == compared(e, own, means::Op::Eq, x, v));
}

/// An order that needs the sign of a zero is that the value is past the literal, or is equal
/// to it and has the sign.
#[verifier::spinoff_prover]
proof fn lemma_parted(
    w: World,
    at: Scope,
    x: MeansValue,
    v: MeansValue,
    minus: bool,
    under: Option<bool>,
    sign: Sign,
    strict: Order,
    first: Predicate,
    is_zero: Predicate,
    last: Predicate,
    second_one: Predicate,
    r: Predicate,
)
    requires
        is_order(sign),
        is_parted(sign, minus),
        strict == if sign is Lt || sign is Le {
            Order::Lt
        } else {
            Order::Gt
        },
        under is Some,
        !minus ==> v != MeansValue::Real(0x8000_0000_0000_0000u64),
        true_when(w, first, at, compared(w.env, w.module.tokenizers, op_of(strict), x, v)),
        true_when(w, is_zero, at, compared(w.env, w.module.tokenizers, means::Op::Eq, x, v)),
        true_when(w, last, at, under->0 == (sign is Lt || sign is Le)),
        forall|p: means::Predicate| #[trigger]
            says(second_one.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![is_zero, last],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                seq![first, second_one],
                ps,
            )),
    ensures
        true_when(w, r, at, placed_so(w, x, v, minus, under, sign)),
{
    let own = w.module.tokenizers;
    let below = sign is Lt || sign is Le;
    let is_apart = compared(w.env, own, op_of(strict), x, v);
    let is_equal = compared(w.env, own, means::Op::Eq, x, v);
    let signed_so = under->0 == below;
    lemma_pair(w, second_one, seq![is_zero, last], at, is_equal, signed_so);
    let hold = seq![is_apart, is_equal && signed_so];
    let of_all = seq![first, second_one];
    assert forall|i: int| 0 <= i < of_all.len() implies true_when(
        w,
        #[trigger] of_all[i],
        at,
        hold[i],
    ) by {}
    lemma_some_of(w, r, of_all, at, hold);
    assert(one_of_them(hold) == (is_apart || is_equal && signed_so)) by {
        assert(hold[0] == is_apart);
        assert(hold[1] == (is_equal && signed_so));
    }
}

/// An order that needs no sign.
proof fn lemma_plain_order(
    of: Val,
    zeros: Option<Term>,
    sign: Sign,
    v: MeansValue,
    minus: bool,
    made: Seq<Reading>,
    why: Seq<char>,
    r: Predicate,
    order: Order,
)
    requires
        is_order(sign),
        order == if !is_parted(sign, minus) {
            order_of(sign)
        } else if sign is Lt || sign is Le {
            Order::Lt
        } else {
            Order::Ge
        },
        is_parted(sign, minus) ==> zeros is None,
        !minus ==> v != MeansValue::Real(0x8000_0000_0000_0000u64),
        forall|ss: Seq<Stands>, w: World, at: Scope, x: MeansValue|
            #![trigger all_stand(made, ss), worth(w, of.term, at, x)]
            admits(w.module, w.env) && all_stand(made, ss) && worth(w, of.term, at, x)
                ==> true_when(
                w,
                r,
                at,
                is_ranged(
                    w.env,
                    w.module.tokenizers,
                    MeansValue::Time(w.run.now),
                    x,
                    of.ty,
                    order,
                    v,
                    ss,
                    second(w.env, why),
                ),
            ),
    ensures
        forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
            #![trigger worth(w, of.term, at, x), carried_so(w, zeros, at, under)]
            admits(w.module, w.env) && worth(w, of.term, at, x) && carried_so(w, zeros, at, under)
                && all_stand(made, seq![Stands::Value(v)]) ==> true_when(
                w,
                r,
                at,
                placed_so(w, x, v, minus, under, sign),
            ),
{
    assert forall|w: World, at: Scope, x: MeansValue, under: Option<bool>|
        #![trigger worth(w, of.term, at, x), carried_so(w, zeros, at, under)]
        admits(w.module, w.env) && worth(w, of.term, at, x) && carried_so(w, zeros, at, under)
            && all_stand(made, seq![Stands::Value(v)]) implies true_when(
        w,
        r,
        at,
        placed_so(w, x, v, minus, under, sign),
    ) by {
        lemma_one_reading(
            w.env,
            w.module.tokenizers,
            MeansValue::Time(w.run.now),
            x,
            of.ty,
            order,
            v,
            second(w.env, why),
        );
    }
}

/// Whether `r` is what the meaning says of two sides of which not only the right
/// one reads a field.
spec fn sides(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr) -> bool {
    forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))]
        joins(node, left, right) && node.at == old.asking && old.fits(q, w, at) && old.merged.is_of(
            whole,
        ) ==> answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))
}

/// Whether it compares these two, in either order.
spec fn joins(node: Expr, left: Expr, right: Expr) -> bool {
    node.says matches Says::Compare(a, _, b) && (left == *a && right == *b || left == *b && right
        == *a)
}

/// Whether `r` is what the meaning says of a condition beside another side.
spec fn beside_condition(old: Lower, r: Cond, condition: Expr, sign: Sign, other: Expr) -> bool {
    forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_condition(q, whole, old.asking, condition, sign, other))]
        old.fits(q, w, at) && old.merged.is_of(whole) ==> answers(
            w,
            r,
            at,
            of_condition(q, whole, old.asking, condition, sign, other),
        )
}

/// False of a field an index has, and no answer else.
spec fn falsely(q: Asked, of: Expr) -> Option<bool> {
    if mapped_in(q, of) {
        Some(false)
    } else {
        None
    }
}

/// A comparison is answered as its sides are, turned or not.
proof fn lemma_as_written(
    old: Lower,
    r: Cond,
    a: Expr,
    s: Sign,
    b: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        sides(old, r, left, sign, right),
        if names_a_field(b) && !names_a_field(a) {
            left == b && sign == meaning::conditions::mirrored(s) && right == a
        } else {
            left == a && sign == s && right == b
        },
    ensures
        forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
            node.says matches Says::Compare(l, t, o) && *l == a && t == s && *o == b && node.at
                == old.asking && old.fits(q, w, at) && old.merged.is_of(whole) ==> answers(
                w,
                r,
                at,
                meaning::conditions::answer(q, whole, node),
            ),
{
    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
        node.says matches Says::Compare(l, t, o) && *l == a && t == s && *o == b && node.at
            == old.asking && old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        meaning::conditions::answer(q, whole, node),
    ) by {
        lemma_answer_sided(q, whole, node, a, s, b, left, sign, right);
        assert(joins(node, left, right));
    }
}

proof fn lemma_answer_sided(
    q: Asked,
    whole: Expr,
    node: Expr,
    a: Expr,
    s: Sign,
    b: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        node.says matches Says::Compare(l, t, o) && *l == a && t == s && *o == b,
        if names_a_field(b) && !names_a_field(a) {
            left == b && sign == meaning::conditions::mirrored(s) && right == a
        } else {
            left == a && sign == s && right == b
        },
    ensures
        meaning::conditions::answer(q, whole, node) == meaning::conditions::sided(
            q,
            whole,
            node,
            left,
            sign,
            right,
        ),
{
    hide(meaning::conditions::sided);
    hide(meaning::conditions::answer);
    hide(names_a_field);
    lemma_compare_answer(q, whole, node);
    lemma_comparison_sides(q, whole, node, a, s, b);
}

/// A comparison is what its sides give, turned where only the right one reads a field.
proof fn lemma_comparison_sides(q: Asked, whole: Expr, node: Expr, a: Expr, s: Sign, b: Expr)
    requires
        node.says matches Says::Compare(l, t, o) && *l == a && t == s && *o == b,
    ensures
        meaning::conditions::comparison(q, whole, node) == if names_a_field(b) && !names_a_field(
            a,
        ) {
            meaning::conditions::sided(q, whole, node, b, meaning::conditions::mirrored(s), a)
        } else {
            meaning::conditions::sided(q, whole, node, a, s, b)
        },
{
    hide(meaning::conditions::of_values);
    hide(meaning::conditions::of_condition);
    hide(meaning::conditions::has_null);
    hide(meaning::conditions::planned_null);
    hide(meaning::conditions::is_condition);
    hide(names_a_field);
    hide(meaning::conditions::text_of_sign);
    hide(meaning::conditions::settled);
    hide(meaning::conditions::answer);
    reveal_with_fuel(meaning::conditions::comparison, 2);
    reveal_with_fuel(meaning::conditions::sided, 2);
}

/// Two fields, or a function of `null`, is a box.
proof fn lemma_sided_box(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        names_a_field(right) && names_a_field(left) || meaning::conditions::has_null(right)
            && !planned_null(right),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                Some(asked(q, text_of_sign(sign), old.asking)),
            ),
    ensures
        sides(old, r, left, sign, right),
{
    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))]
        joins(node, left, right) && node.at == old.asking && old.fits(q, w, at) && old.merged.is_of(
            whole,
        ) implies answers(
        w,
        r,
        at,
        meaning::conditions::sided(q, whole, node, left, sign, right),
    ) by {
        assert(meaning::conditions::sided(q, whole, node, left, sign, right) == Some(
            asked(q, text_of_sign(sign), node.at),
        ));
        assert(old.fits(q, w, at));
    }
}

proof fn lemma_sided_condition(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !names_a_field(right),
        meaning::conditions::has_null(right) ==> planned_null(right),
        is_truth(left),
        beside_condition(old, r, left, sign, right),
    ensures
        sides(old, r, left, sign, right),
{
    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))]
        joins(node, left, right) && node.at == old.asking && old.fits(q, w, at) && old.merged.is_of(
            whole,
        ) implies answers(
        w,
        r,
        at,
        meaning::conditions::sided(q, whole, node, left, sign, right),
    ) by {
        assert(meaning::conditions::sided(q, whole, node, left, sign, right) == of_condition(
            q,
            whole,
            node.at,
            left,
            sign,
            right,
        ));
    }
}

proof fn lemma_sided_turned(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !names_a_field(right),
        meaning::conditions::has_null(right) ==> planned_null(right),
        !is_truth(left),
        is_truth(right),
        beside_condition(old, r, right, meaning::conditions::mirrored(sign), left),
    ensures
        sides(old, r, left, sign, right),
{
    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))]
        joins(node, left, right) && node.at == old.asking && old.fits(q, w, at) && old.merged.is_of(
            whole,
        ) implies answers(
        w,
        r,
        at,
        meaning::conditions::sided(q, whole, node, left, sign, right),
    ) by {
        assert(meaning::conditions::sided(q, whole, node, left, sign, right) == of_condition(
            q,
            whole,
            node.at,
            right,
            meaning::conditions::mirrored(sign),
            left,
        ));
    }
}

proof fn lemma_sided_values(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !names_a_field(right),
        meaning::conditions::has_null(right) ==> planned_null(right),
        !is_truth(left),
        !is_truth(right),
        compares(old, r, left, sign, right),
    ensures
        sides(old, r, left, sign, right),
{
    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))]
        joins(node, left, right) && node.at == old.asking && old.fits(q, w, at) && old.merged.is_of(
            whole,
        ) implies answers(
        w,
        r,
        at,
        meaning::conditions::sided(q, whole, node, left, sign, right),
    ) by {
        assert(meaning::conditions::sided(q, whole, node, left, sign, right) == of_values(
            q,
            whole,
            node.at,
            left,
            sign,
            right,
        ));
    }
}

/// Nothing boxes two literals.
proof fn lemma_literal_shape_of(of: Expr)
    ensures
        literal_in(of) is Some ==> !is_truth(of),
{
}

/// No field stands under the signs of what is `null`.
proof fn lemma_null_no_field(of: Expr)
    requires
        planned_null(of),
    ensures
        meaning::conditions::signed_field(of) is None,
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_null_no_field(*x);
    }
}

/// A side that reads an optional field beside another has arithmetic with a
/// `null`, or is what `nulls_in` calls so.
proof fn lemma_beside_optional(q: Asked, of: Expr)
    requires
        meaning::conditions::optional_beside(q, of),
    ensures
        meaning::conditions::run_with_null(of) || meaning::conditions::optional_among(of),
{
    let beside = |x: Expr|
        meaning::conditions::is_run(x) && meaning::conditions::unmapped_in(q, x) && mapped_in(q, x);
    assert forall|x: Expr| #[trigger] beside(x) implies anywhere(x, meaning::conditions::runs())
        && anywhere(x, meaning::conditions::optionals()) by {
        let unmapped = |y: Expr|
            y.says matches Says::Field { name, optional } && optional && !is_mapped(q, name@);
        if anywhere(x, unmapped) {
            lemma_more(x, unmapped, meaning::conditions::optionals());
        }
    }
    lemma_within(of, beside, meaning::conditions::runs());
    lemma_within(of, beside, meaning::conditions::optionals());
}

/// What has one part has what every such part has.
proof fn lemma_within(of: Expr, test: spec_fn(Expr) -> bool, has: spec_fn(Expr) -> bool)
    requires
        anywhere(of, test),
        forall|x: Expr| #[trigger] test(x) ==> anywhere(x, has),
    ensures
        anywhere(of, has),
    decreases of,
{
    lemma_parts_smaller(of);
    if !test(of) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
        lemma_within(parts_of(of)[i], test, has);
    }
}

/// What reads two names reads a field.
proof fn lemma_two_read(of: Expr)
    requires
        meaning::conditions::optional_among(of),
    ensures
        names_a_field(of),
{
    let (a, b) = choose|a: Seq<char>, b: Seq<char>|
        a != b && #[trigger] anywhere(of, meaning::conditions::named_by(a)) && #[trigger] anywhere(
            of,
            meaning::conditions::named_by(b),
        );
    assert forall|x: Expr| #[trigger] meaning::conditions::named_by(a)(x) implies names_a_field(
        x,
    ) by {
        lemma_names(x);
    }
    lemma_anywhere_names(of, meaning::conditions::named_by(a));
}

/// Two numbers are in the order Java puts them in.
proof fn lemma_numbers_answer(
    old: Lower,
    r: Cond,
    left: Expr,
    sign: Sign,
    right: Expr,
    order: Ordering,
)
    requires
        literal_in(left) is Some,
        literal_in(right) is Some,
        order_of_numbers(itself(literal_in(left)->0), itself(literal_in(right)->0)) == Some(order),
        r.has is None,
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> true_when(w, r.holds, at, holds_in(sign, order)),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        lemma_literals_values(q, whole, old.asking, left, sign, right);
        lemma_numbers(q, itself(literal_in(left)->0), sign, itself(literal_in(right)->0), order);
        assert(true_when(w, r.holds, at, holds_in(sign, order)));
    }
}

/// Two texts are in the order Java puts them in.
proof fn lemma_texts_answer(
    old: Lower,
    r: Cond,
    left: Expr,
    sign: Sign,
    right: Expr,
    x: Seq<char>,
    y: Seq<char>,
    order: Ordering,
)
    requires
        literal_in(left) == Some(Written::Text(x)),
        literal_in(right) == Some(Written::Text(y)),
        is_order(sign),
        order == order_of_units(x, y),
        r.has is None,
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> true_when(w, r.holds, at, holds_in(sign, order)),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        lemma_literals_values(q, whole, old.asking, left, sign, right);
        lemma_units(q, x, sign, y, order);
        assert(true_when(w, r.holds, at, holds_in(sign, order)));
    }
}

proof fn lemma_unlike_answer(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        literal_in(left) matches Some(a) && literal_in(right) matches Some(b) && !of_a_kind(a, b)
            && !(a is Null) && !(b is Null),
        forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        lemma_literals_values(q, whole, old.asking, left, sign, right);
        assert(of_values(q, whole, old.asking, left, sign, right) is None);
    }
}

/// An order of what is `null` without a field, or of a remainder of `null`.
proof fn lemma_unordered_answer(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        unordered(left, sign),
        !names_a_field(left) && (forall|w: World, at: Scope| #[trigger] answers(w, r, at, None))
            || forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(w, r, at, falsely(q, left)),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(of_values(q, whole, old.asking, left, sign, right) == falsely(q, left));
        if !names_a_field(left) {
            lemma_no_field(q, left);
        }
        assert(old.fits(q, w, at));
    }
}

/// A box, of what the meaning boxes.
pub(super) proof fn lemma_values_box(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !unordered(left, sign),
        !names_a_field(right),
        meaning::conditions::run_with_null(left) && (planned_null(right) ==> is_order(sign))
            || meaning::conditions::optional_among(left) && (is_order(sign) || !planned_null(
            right,
        )),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                Some(asked(q, text_of_sign(sign), old.asking)),
            ),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(boxed_run(q, left, sign, right));
        assert(of_values(q, whole, old.asking, left, sign, right) == Some(
            asked(q, text_of_sign(sign), old.asking),
        ));
        assert(old.fits(q, w, at));
    }
}

/// A box, of what reads a `scaled_float`.
proof fn lemma_scaled_box(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !unordered(left, sign),
        !planned_null(right),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> (anywhere(left, scaled_field(q)) || anywhere(
                right,
                scaled_field(q),
            )) && answers(w, r, at, Some(asked(q, text_of_sign(sign), old.asking))),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        reveal(meaning::conditions::scaled_beside);
        assert(meaning::conditions::scaled_beside(q, left, right));
        assert(of_values(q, whole, old.asking, left, sign, right) == Some(
            asked(q, text_of_sign(sign), old.asking),
        ));
        assert(old.fits(q, w, at));
    }
}

/// A box, of a division that may fail beside `null`.
proof fn lemma_risky_box(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !unordered(left, sign),
        planned_null(right),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> anywhere(left, meaning::conditions::risky_division(q))
                && answers(w, r, at, Some(asked(q, text_of_sign(sign), old.asking))),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(boxed_run(q, left, sign, right));
        assert(of_values(q, whole, old.asking, left, sign, right) == Some(
            asked(q, text_of_sign(sign), old.asking),
        ));
        assert(old.fits(q, w, at));
    }
}

/// Whether `with_null` may be asked.
proof fn lemma_followable_null(old: Lower, left: Expr, sign: Sign, right: Expr)
    requires
        planned_null(right),
        !names_a_field(right),
        is_order(sign) ==> unordered(left, sign) || !meaning::conditions::run_with_null(left)
            && !meaning::conditions::optional_among(left),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> !anywhere(left, meaning::conditions::risky_division(q)),
    ensures
        followable(old, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger old.fits(q, w, at), old.merged.is_of(whole)]
        old.fits(q, w, at) && old.merged.is_of(whole) implies !boxed_run(q, left, sign, right)
        && !twice_box(q, whole, left, sign, right) by {
        lemma_no_field(q, right);
        if is_order(sign) && !unordered(left, sign) && meaning::conditions::optional_beside(
            q,
            left,
        ) {
            lemma_beside_optional(q, left);
        }
    }
}

/// Whether `compared` may be asked: no arithmetic of it has a `null` or an
/// optional field beside another, and no other `==` makes a list of it.
proof fn lemma_followable(old: Lower, left: Expr, sign: Sign, right: Expr)
    requires
        !names_a_field(right),
        !meaning::conditions::run_with_null(left),
        !meaning::conditions::optional_among(left),
        !planned_null(right),
        forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger old.fits(q, w, at), old.merged.is_of(whole)]
            old.fits(q, w, at) && old.merged.is_of(whole) ==> !twice_box(
                q,
                whole,
                left,
                sign,
                right,
            ),
    ensures
        followable(old, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger old.fits(q, w, at), old.merged.is_of(whole)]
        old.fits(q, w, at) && old.merged.is_of(whole) implies !boxed_run(q, left, sign, right)
        && !twice_box(q, whole, left, sign, right) by {
        lemma_no_field(q, right);
        if meaning::conditions::optional_beside(q, left) {
            lemma_beside_optional(q, left);
        }
    }
}

proof fn lemma_twice_answer(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !unordered(left, sign),
        !is_order(sign),
        names_a_field(left),
        !names_a_field(right),
        !planned_null(right),
        forall|whole: Expr| #[trigger] old.merged.is_of(whole) ==> is_twice(whole, unplussed(left)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> another_in_a_list(q, left, right),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                Some(asked(q, text_of_sign(sign), old.asking)),
            ),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(another_in_a_list(q, left, right));
        assert(twice_box(q, whole, left, sign, right));
        assert(of_values(q, whole, old.asking, left, sign, right) == Some(
            asked(q, text_of_sign(sign), old.asking),
        ));
    }
}

proof fn lemma_condition_boxed(old: Lower, r: Cond, condition: Expr, sign: Sign, other: Expr)
    requires
        is_order(sign) && other.says is Null ==> names_a_field(condition),
        !is_order(sign) ==> literal_in(other) is None,
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                Some(asked(q, text_of_sign(sign), old.asking)),
            ),
    ensures
        beside_condition(old, r, condition, sign, other),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_condition(q, whole, old.asking, condition, sign, other))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_condition(q, whole, old.asking, condition, sign, other),
    ) by {
        assert(of_condition(q, whole, old.asking, condition, sign, other) == Some(
            asked(q, text_of_sign(sign), old.asking),
        ));
        assert(old.fits(q, w, at));
    }
}

proof fn lemma_condition_unread(old: Lower, r: Cond, condition: Expr, sign: Sign, other: Expr)
    requires
        is_order(sign),
        other.says is Null,
        !names_a_field(condition),
        forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
    ensures
        beside_condition(old, r, condition, sign, other),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_condition(q, whole, old.asking, condition, sign, other))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_condition(q, whole, old.asking, condition, sign, other),
    ) by {
        assert(!meaning::conditions::is_condition(other));
        assert(of_condition(q, whole, old.asking, condition, sign, other) is None);
    }
}

/// A field that is not optional.
spec fn asked_field(of: Expr) -> bool {
    of.says matches Says::Field { optional, .. } && !optional
}

/// What the index finds of a field beside a literal.
spec fn found(q: Asked, of: Expr, sign: Sign, literal: Written) -> bool {
    of_index(q, field_name(of), type_in(q, of), sign, literal)
}

/// Whether only the index says what a field is beside such a reading.
spec fn is_asked(of: Reading, ordering: bool) -> bool {
    match of {
        Reading::Unread => true,
        Reading::Moment(_) => !ordering,
        Reading::Network(_) | Reading::Version => ordering,
        _ => false,
    }
}

/// What a field beside a literal answers: what the index finds where one has it, and
/// else what `null` is beside the literal.
spec fn field_answer(q: Asked, of: Expr, sign: Sign, literal: Written) -> Option<bool> {
    if mapped_in(q, of) {
        Some(found(q, of, sign, literal))
    } else if is_order(sign) {
        None
    } else {
        Some(sign is Ne)
    }
}

/// A literal as the index has it is no `null`, and is minus zero only beside a double.
proof fn lemma_held(q: Asked, name: Seq<char>, ty: Ty, of: Written)
    requires
        !(of is Null),
        !(field_kind(q, name, ty) is Unknown && is_minus_zero_written(of)),
    ensures
        !(indexed_as(field_kind(q, name, ty), of) is Null),
        is_minus_zero_written(indexed_as(field_kind(q, name, ty), of)) ==> ty is Double,
{
}

/// The mapping of a field that is optional is what `mapped_in` says.
proof fn lemma_mapped_first(q: Asked, of: Expr, named: Option<String>)
    requires
        of.says is Field,
        named matches Some(name) ==> (of.says matches Says::Field { name: own, .. } && name@
            == own@),
    ensures
        of.says matches Says::Field { name, optional } && mapped_in(q, of) == (!optional
            || is_mapped(q, name@)),
        named matches Some(name) ==> any_mapped(q, seq![name]) == is_mapped(q, field_name(of)),
{
    lemma_field_bare(q, of);
    if let Some(name) = named {
        let all = seq![name];
        assert(all[0]@ == field_name(of));
        if is_mapped(q, field_name(of)) {
            assert(is_mapped(q, all[0]@));
        }
    }
}

/// A value that is not there is what no reading finds that the module itself compares.
proof fn lemma_nothing_said(
    e: Env,
    own: Map<Seq<char>, Seq<char>>,
    now: MeansValue,
    v: MeansValue,
    ty: Ty,
    order: Order,
    literal: MeansValue,
    made: Seq<Reading>,
    of: Seq<Stands>,
    ordering: bool,
    as_version: bool,
)
    requires
        !there(v),
        all_stand(made, of),
        forall|i: int| 0 <= i < made.len() ==> !is_asked(#[trigger] made[i], ordering),
    ensures
        !ordering ==> !is_literal(e, own, v, ty, literal, of),
        ordering ==> !is_ranged(e, own, now, v, ty, order, literal, of, as_version),
{
    reveal(stands);
    assert forall|op: means::Op, other: MeansValue| !#[trigger] compared(e, own, op, v, other) by {}
    assert forall|i: int| 0 <= i < of.len() implies (!ordering ==> !is_one(
        e,
        own,
        v,
        ty,
        literal,
        #[trigger] of[i],
    )) && (ordering ==> !is_beside(e, own, now, v, ty, order, literal, of[i]) && !(
    of[i] is Version)) by {
        assert(stands(made[i], of[i]));
        assert(!is_asked(made[i], ordering));
    }
}

/// What the index finds of a field of a type, minus zero beside a double and the rest.
#[verifier::spinoff_prover]
proof fn lemma_index_is(q: Asked, name: Seq<char>, ty: Ty, sign: Sign, literal: Written)
    requires
        !(literal is Null),
    ensures
        ({
            let v = value_of(q, name);
            let held = indexed_as(field_kind(q, name, ty), literal);
            let all = beside(held, ty);
            of_index(q, name, ty, sign, literal) == if ty is Double && is_minus_zero_written(held) {
                meaning::conditions::beside_minus_zero(q, v, sign)
            } else {
                match sign {
                    Sign::Eq => is_literal(q.env, q.own, v, ty, itself(held), all),
                    Sign::Ne => !is_literal(q.env, q.own, v, ty, itself(held), all),
                    _ => is_ranged(
                        q.env,
                        q.own,
                        MeansValue::Time(q.now),
                        v,
                        ty,
                        order_of(sign),
                        itself(held),
                        all,
                        second(q.env, open_name("version"@)),
                    ),
                }
            }
        }),
{
    hide(is_literal);
    hide(is_ranged);
    hide(indexed_as);
    hide(beside);
    hide(field_kind);
    hide(meaning::conditions::beside_minus_zero);
    hide(compared);
    hide(second);
    hide(order_of);
    hide(value_of);
    lemma_converted(q, name, ty, value_of(q, name), sign, literal);
}

/// What the index finds of a field, minus zero beside a double and the rest.
#[verifier::spinoff_prover]
proof fn lemma_field_is(q: Asked, of: Expr, sign: Sign, literal: Written)
    requires
        of.says is Field,
        !(literal is Null),
    ensures
        ({
            let (name, ty) = (field_name(of), type_in(q, of));
            let v = value_of(q, name);
            let held = indexed_as(field_kind(q, name, ty), literal);
            let all = beside(held, ty);
            found(q, of, sign, literal) == if ty is Double && is_minus_zero_written(held) {
                meaning::conditions::beside_minus_zero(q, v, sign)
            } else {
                match sign {
                    Sign::Eq => is_literal(q.env, q.own, v, ty, itself(held), all),
                    Sign::Ne => !is_literal(q.env, q.own, v, ty, itself(held), all),
                    _ => is_ranged(
                        q.env,
                        q.own,
                        MeansValue::Time(q.now),
                        v,
                        ty,
                        order_of(sign),
                        itself(held),
                        all,
                        second(q.env, open_name("version"@)),
                    ),
                }
            }
        }),
{
    hide(of_index);
    hide(is_literal);
    hide(is_ranged);
    hide(indexed_as);
    hide(beside);
    hide(type_in);
    lemma_index_is(q, field_name(of), type_in(q, of), sign, literal);
}

/// What a field reads is itself, optional or sure.
proof fn lemma_field_reads(start: Lower, read: Lower, of: Expr, q: Asked)
    requires
        of.says is Field,
        start.reads.optional@.len() == 0,
        !start.reads.sure,
        went_on(start, read, reads(of)),
    ensures
        of.says matches Says::Field { optional, .. } && read.reads.sure == !optional && (optional
            ==> read.reads.optional@.len() > 0 && any_mapped(q, read.reads.optional@) == mapped_in(
            q,
            of,
        )),
{
    lemma_field_bare(q, of);
    reveal_with_fuel(all_optional, 2);
    let all = reads(of);
    let names = read.reads.optional@;
    if let Says::Field { name, optional } = of.says {
        assert(all =~= seq![(name@, optional)]);
        assert(all[0].1 == optional);
        if optional {
            assert(views(names) =~= seq![name@]);
            assert(names.len() == 1);
            assert(views(names)[0] == names[0]@);
        }
    }
}

/// Whether it is a text that Java reads as minus zero.
spec fn is_minus_zero_text(of: Written) -> bool {
    of matches Written::Text(text) && is_text_of_minus_zero(text)
}

/// Whether it is the number -0.0.
spec fn is_minus_zero_written(of: Written) -> bool {
    of matches Written::Real(bits, _) && bits == 0x8000_0000_0000_0000u64
}

/// What may be asked of the index beside a field: anything of one that every
/// event's index has, and of an optional one only what finds nothing where no
/// index has it. Not of a text that Java reads as minus zero, where nobody gave the type.
spec fn askable(q: Asked, of: Expr, sign: Sign, literal: Written) -> bool {
    &&& !(number_kind(q, of) is Unknown && is_minus_zero_text(literal))
    &&& of.says matches Says::Field { optional, .. } && (optional ==> {
        let ty = type_in(q, of);
        &&& sign is Eq || sign is Ne
        &&& ty is Unknown || ty is Text || (ty is Int || ty is Long || ty is Double) && !(
        literal is Text)
    })
}

/// Whether a field of a kind reads a literal as it is: no `float` rounds it, and
/// no `double` reads a text.
spec fn read_plainly(kind: meaning::conditions::Kind, of: Written) -> bool {
    !(kind is Float) && !(kind is Double && of is Text)
}

/// The kind of a field is that of its type, or `float`.
proof fn lemma_field_kind(q: Asked, of: Expr)
    requires
        of.says is Field,
    ensures
        number_kind(q, of) == field_kind(q, field_name(of), type_in(q, of)),
{
    reveal_with_fuel(number_kind, 2);
    reveal_with_fuel(type_in, 2);
}

/// Beside what is no `float`, and not a text beside a `double`, a literal as the
/// index has it is still a number that is not -0.0, and is not `null`.
proof fn lemma_indexed(kind: meaning::conditions::Kind, of: Written, ty: Ty)
    requires
        read_plainly(kind, of),
        !(of is Null),
        !is_minus_zero_written(of),
    ensures
        !(indexed_as(kind, of) is Null),
        !is_minus_zero_written(indexed_as(kind, of)),
{
    assert(!past_whole(0x8000_0000_0000_0000u64)) by {
        assert(0x8000_0000_0000_0000u64 % 0x8000_0000_0000_0000u64 == 0);
    }
}

/// What the index makes of a literal does not change what it finds.
proof fn lemma_converted(q: Asked, name: Seq<char>, ty: Ty, v: MeansValue, sign: Sign, of: Written)
    requires
        !(of is Null),
    ensures
        ({
            let held = indexed_as(field_kind(q, name, ty), of);
            let all = meaning::conditions::readings(q, name, ty, of);
            &&& is_literal(q.env, q.own, v, ty, itself(held), all) == is_literal(
                q.env,
                q.own,
                v,
                ty,
                itself(of),
                all,
            )
            &&& is_ranged(
                q.env,
                q.own,
                MeansValue::Time(q.now),
                v,
                ty,
                order_of(sign),
                itself(held),
                all,
                second(q.env, open_name("version"@)),
            ) == is_ranged(
                q.env,
                q.own,
                MeansValue::Time(q.now),
                v,
                ty,
                order_of(sign),
                itself(of),
                all,
                second(q.env, open_name("version"@)),
            )
        }),
{
    let kind = field_kind(q, name, ty);
    let held = indexed_as(kind, of);
    let all = meaning::conditions::readings(q, name, ty, of);
    if held != of {
        assert(ty is Int || ty is Long || ty is Double);
        assert(!(held is Text) && !(held is Null));
        assert(all =~= seq![Stands::Value(itself(held))]);
        assert forall|one: MeansValue|
            #![trigger is_one(q.env, q.own, v, ty, one, all[0])]
            is_one(q.env, q.own, v, ty, one, all[0]) == compared(
                q.env,
                q.own,
                means::Op::Eq,
                v,
                itself(held),
            ) by {}
        assert forall|one: MeansValue|
            #![trigger is_beside(q.env, q.own, MeansValue::Time(q.now), v, ty, order_of(sign), one, all[0])]
            is_beside(q.env, q.own, MeansValue::Time(q.now), v, ty, order_of(sign), one, all[0])
                == compared(q.env, q.own, op_of(order_of(sign)), v, itself(held)) by {}
    }
}

/// What `of_index` is, where the literal is no minus zero and the field no `float`.
proof fn lemma_of_index(q: Asked, name: Seq<char>, ty: Ty, sign: Sign, of: Written)
    requires
        !(of is Null),
        !is_minus_zero_written(of),
        read_plainly(field_kind(q, name, ty), of),
    ensures
        of_index(q, name, ty, sign, of) == ({
            let v = value_of(q, name);
            let all = meaning::conditions::readings(q, name, ty, of);
            match sign {
                Sign::Eq => is_literal(q.env, q.own, v, ty, itself(of), all),
                Sign::Ne => !is_literal(q.env, q.own, v, ty, itself(of), all),
                _ => is_ranged(
                    q.env,
                    q.own,
                    MeansValue::Time(q.now),
                    v,
                    ty,
                    order_of(sign),
                    itself(of),
                    all,
                    second(q.env, open_name("version"@)),
                ),
            }
        }),
{
    lemma_indexed(field_kind(q, name, ty), of, ty);
}

/// A field that is not optional is read and makes the script sure.
proof fn lemma_field_read(start: Lower, read: Lower, of: Expr)
    requires
        asked_field(of),
        went_on(start, read, reads(of)),
    ensures
        read.reads.sure,
{
    assert(reads(of) =~= seq![(field_name(of), false)]);
    assert(!reads(of)[0].1);
}

/// A field beside a literal is what the index finds of it.
proof fn lemma_field_values_answer(
    old: Lower,
    r: Cond,
    left: Expr,
    sign: Sign,
    right: Expr,
    of: Written,
)
    requires
        left.says is Field,
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> askable(q, left, sign, of),
        !(of is Null),
        !is_minus_zero_written(of),
        literal_in(right) == Some(of),
        followable(old, left, sign, right),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> !anywhere(left, scaled_field(q)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(w, r, at, Some(found(q, left, sign, of))),
    ensures
        compares(old, r, left, sign, right),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(old.merged.is_of(whole));
        assert(!boxed_run(q, left, sign, right) && !twice_box(q, whole, left, sign, right));
        assert(old.fits(q, w, at));
        assert(old.fits(q, w, at));
        lemma_field_values(q, whole, old.asking, left, sign, right, of);
    }
}

/// What two values answer where no box is made of them, one side being no `null`.
#[verifier::spinoff_prover]
proof fn lemma_values_unboxed(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        !planned_null(right),
        !unordered(left, sign),
        !boxed_run(q, left, sign, right),
        !twice_box(q, whole, left, sign, right),
        !twice_box(q, whole, right, sign, left),
        !named_beside_null(left, sign, right),
        !meaning::conditions::computed_beside(q, left, right),
        !meaning::conditions::minus_zero_unknown(q, left, right),
        !meaning::conditions::unsure_text_order(q, left, sign, right),
        !meaning::conditions::scaled_beside(q, left, right),
    ensures
        of_values(q, whole, at, left, sign, right) == if mapped_in(q, left) {
            Some(meaning::conditions::beside_constant(q, at, left, sign, right))
        } else if mapped_in(q, right) {
            Some(
                meaning::conditions::beside_constant(
                    q,
                    at,
                    right,
                    meaning::conditions::mirrored(sign),
                    left,
                ),
            )
        } else {
            meaning::conditions::both_constant(q, left, sign, right)
        },
{
    hide(boxed_run);
    hide(twice_box);
    hide(named_beside_null);
    hide(meaning::conditions::computed_beside);
    hide(meaning::conditions::minus_zero_unknown);
    hide(meaning::conditions::beside_constant);
    hide(meaning::conditions::both_constant);
    hide(meaning::conditions::constant);
    hide(meaning::conditions::planned);
    hide(meaning::conditions::nulled);
    hide(meaning::conditions::unsure_sum);
    hide(unordered);
    hide(mapped_in);
}

/// Nothing else boxes a field beside such a literal.
#[verifier::spinoff_prover]
proof fn lemma_field_values(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    of: Written,
)
    requires
        left.says is Field,
        askable(q, left, sign, of),
        !(of is Null),
        !is_minus_zero_written(of),
        literal_in(right) == Some(of),
        !anywhere(left, scaled_field(q)),
        !boxed_run(q, left, sign, right),
        !twice_box(q, whole, left, sign, right),
    ensures
        of_values(q, whole, at, left, sign, right) == Some(found(q, left, sign, of)),
{
    hide(of_values);
    hide(boxed_run);
    hide(twice_box);
    hide(named_beside_null);
    hide(meaning::conditions::computed_beside);
    hide(meaning::conditions::minus_zero_unknown);
    hide(meaning::conditions::beside_constant);
    hide(meaning::conditions::both_constant);
    hide(meaning::conditions::nulled);
    hide(unordered);
    hide(mapped_in);
    hide(found);
    hide(type_in);
    hide(anywhere);
    hide(number_kind);
    hide(meaning::conditions::constant);
    hide(meaning::conditions::planned);
    lemma_field_unboxed(q, whole, left, sign, right, of);
    lemma_null_written(right);
    lemma_values_unboxed(q, whole, at, left, sign, right);
    if mapped_in(q, left) {
        lemma_field_beside(q, at, left, sign, right, of);
    } else {
        lemma_field_unmapped(q, left, sign, right, of);
    }
}

/// An optional field that no index has: `==` finds nothing and `!=` everything,
/// which is what its index finds of a value that is not there.
proof fn lemma_field_unmapped(q: Asked, left: Expr, sign: Sign, right: Expr, of: Written)
    requires
        askable(q, left, sign, of),
        !mapped_in(q, left),
        !(of is Null),
        !is_minus_zero_written(of),
        literal_in(right) == Some(of),
    ensures
        !mapped_in(q, right),
        meaning::conditions::both_constant(q, left, sign, right) == Some(found(q, left, sign, of)),
{
    lemma_field_bare(q, left);
    lemma_null_written(right);
    assert(!names_a_field(right)) by {
        lemma_literal_no_name(right);
    }
    lemma_no_field(q, right);
    assert(!planned_null(right));
    assert(!(right.says is Null));
    assert(meaning::conditions::planned(q, right) == itself(of));
    assert(!(itself(of) is Missing));
    assert(meaning::conditions::constant(q, left) == MeansValue::Missing) by {
        lemma_absent_constant(q, left);
    }
    lemma_nothing(q, field_name(left), type_in(q, left), of);
    assert(!meaning::conditions::meets(q, MeansValue::Missing, Sign::Eq, itself(of))) by {
        super::computed::lemma_missing_meets(q, Sign::Eq, itself(of));
    }
    assert(sign is Eq || sign is Ne);
    assert(field_kind(q, field_name(left), type_in(q, left)) is Float ==> type_in(
        q,
        left,
    ) is Double);
}

/// The value of a field that no index has, as of a constant.
proof fn lemma_absent_constant(q: Asked, of: Expr)
    requires
        of.says is Field,
        !there(value_of(q, field_name(of))),
    ensures
        meaning::conditions::constant(q, of) == MeansValue::Missing,
{
    lemma_field_bare(q, of);
    reveal_with_fuel(meaning::values::computed, 2);
    reveal_with_fuel(meaning::values::reads, 2);
}

/// What is not there is equal to nothing.
proof fn lemma_compared_missing(e: Env, own: Map<Seq<char>, Seq<char>>, v: MeansValue)
    requires
        !there(v),
    ensures
        forall|other: MeansValue| !#[trigger] compared(e, own, means::Op::Eq, v, other),
{
}

/// A value that is not there is what no reading of such a literal finds.
proof fn lemma_nothing(q: Asked, name: Seq<char>, ty: Ty, of: Written)
    requires
        !there(value_of(q, name)),
        !(of is Null),
        ty is Unknown || ty is Text || (ty is Int || ty is Long || ty is Double) && !(of is Text),
    ensures
        !is_literal(
            q.env,
            q.own,
            value_of(q, name),
            ty,
            itself(of),
            meaning::conditions::readings(q, name, ty, of),
        ),
{
    let v = value_of(q, name);
    let all = meaning::conditions::readings(q, name, ty, of);
    lemma_compared_missing(q.env, q.own, v);
    assert forall|i: int| 0 <= i < all.len() implies !is_one(
        q.env,
        q.own,
        v,
        ty,
        itself(of),
        #[trigger] all[i],
    ) by {}
}

/// A field is no place alone, and nothing is computed of it beside a number.
proof fn lemma_field_said(q: Asked, left: Expr, right: Expr)
    requires
        left.says is Field,
    ensures
        !only_places(left),
        !meaning::conditions::unsaid_beside(q, left, right),
        names_a_field(left),
{
    let name = field_name(left);
    assert(needed(left) =~= seq![name]);
    assert(needed(left)[0] == name);
    assert(needed(left).contains(name));
    assert(meaning::conditions::product(left) is None);
}

/// No other box is made of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_field_unboxed(
    q: Asked,
    whole: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
    of: Written,
)
    requires
        left.says is Field,
        !(of is Null),
        !is_minus_zero_written(of),
        literal_in(right) == Some(of),
        !(number_kind(q, left) is Unknown && is_minus_zero_text(of)),
        !anywhere(left, scaled_field(q)),
    ensures
        !unordered(left, sign),
        !twice_box(q, whole, right, sign, left),
        !named_beside_null(left, sign, right),
        !meaning::conditions::computed_beside(q, left, right),
        !meaning::conditions::minus_zero_unknown(q, left, right),
        !meaning::conditions::unsure_text_order(q, left, sign, right),
        !meaning::conditions::scaled_beside(q, left, right),
{
    hide(only_places);
    hide(meaning::conditions::unsaid_beside);
    hide(meaning::conditions::names_on_the_way);
    reveal(meaning::conditions::unsure_text_order);
    reveal(meaning::conditions::scaled_beside);
    lemma_field_said(q, left, right);
    lemma_field_bare(q, left);
    lemma_null_written(right);
    assert(!planned_null(left)) by {
        lemma_planned_null(left);
    }
    assert(!planned_null(right));
    assert(!names_a_field(right)) by {
        lemma_planned_null(right);
        lemma_literal_no_name(right);
    }
    lemma_scaled_none(q, right);
}

/// A literal names no field.
proof fn lemma_literal_no_name(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !names_a_field(of),
    decreases of,
{
    lemma_names(of);
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_literal_no_name(*x);
    }
}

/// What a field is by its signs and its names.
proof fn lemma_field_bare(q: Asked, of: Expr)
    requires
        of.says is Field,
    ensures
        literal_in(of) is None,
        names_a_field(of),
        mapped_in(q, of) == (of.says matches Says::Field { name, optional } && (!optional
            || is_mapped(q, name@))),
        !meaning::conditions::is_product(of),
        meaning::conditions::bare(q, of) == of,
        meaning::conditions::signed_field(of) == Some((of, false)),
{
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= Seq::<Expr>::empty());
    lemma_names(of);
}

/// The index is what such a field is asked of.
proof fn lemma_field_beside(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    of: Written,
)
    requires
        left.says is Field,
        !(of is Null),
        literal_in(right) == Some(of),
    ensures
        meaning::conditions::beside_constant(q, at, left, sign, right) == found(q, left, sign, of),
{
    hide(of_index);
    lemma_field_bare(q, left);
    lemma_null_written(right);
    assert(!planned_null(right));
    assert(!(right.says is Null));
    assert(meaning::conditions::planned(q, right) == itself(of));
    assert(!(itself(of) is Missing));
    assert(meaning::conditions::gone_over(false, of) == of);
}

/// A script that is false of all it goes through is false.
proof fn lemma_never(
    start: Lower,
    read: Lower,
    of: Expr,
    last: Predicate,
    r: Predicate,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        start.fits(q, w, at),
        start.reads.script matches Some(b) && b@.len() == 0,
        read.reads.script is Some,
        ({
            let after = read.reads.script->0@;
            &&& chain::columns(after) == columns_of(renamed(start.renamed), reads(of))
            &&& keeps_sound(start, start.reads.script->0@, after)
            &&& chain::ended(after, r, last)
        }),
        forall|here: Scope| #[trigger] true_when(w, last, here, false),
    ensures
        true_when(w, r, at, false),
{
    let after = read.reads.script->0@;
    let fields = reads(of);
    let hold = |p: Seq<MeansValue>| false;
    assert(chain::sound(w, at, start.reads.script->0@));
    assert(chain::sound(w, at, after));
    assert(chain::of_fields(q, at, after, fields)) by {
        assert(chain::columns(after) =~= fields.map_values(
            |f: (Seq<char>, bool)| column_of(read_as(q.renamed, f.0)),
        ));
    }
    assert(chain::answers(q, w, at, after, fields, last, hold));
    assert(true_when(
        w,
        r,
        at,
        exists|picks: Seq<MeansValue>| #[trigger] are_picks(q, fields, picks) && hold(picks),
    ));
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// What a literal stands for beside a value. Beside one that is computed it is
    /// only itself.
    #[verus_spec(r =>
        requires
            !(literal.means() is Null),
        ensures
            self.reads.script is None ==> all_stand(r@, beside(literal.means(), of.ty)),
            self.reads.script is Some ==> all_stand(r@, seq![Stands::Value(itself(literal.means()))]),
    )]
    fn readings(&self, of: &Val, literal: &Literal) -> Vec<Reading> {
        if self.reads.script.is_some() {
            let r = vec![Reading::Value(literal.term())];
            proof! { reveal(stands); }
            r
        } else {
            literal.beside(of.ty)
        }
    }
}
