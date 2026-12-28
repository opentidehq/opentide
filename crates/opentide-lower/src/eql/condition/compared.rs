//! Comparisons of a side with a number, a text or a truth.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
use super::kinds::{Kind, Over, as_indexed, has_connective, is_above_zero, unsigned};
#[cfg(verus_keep_ghost)]
use super::nulls::sign_of;
#[cfg(verus_keep_ghost)]
use super::planned::{
    holds_in, lemma_compare_answer, lemma_literals_values, lemma_numbers, order_of_numbers,
};
use super::script::{Number, signed};
#[cfg(verus_keep_ghost)]
use super::script::{columns_of, keeps_sound};
#[cfg(verus_keep_ghost)]
use super::shape::{
    any_mapped, is_sure, lemma_anywhere_names, lemma_more, lemma_names, lemma_no_field,
    lemma_planned_null, lemma_sure_mapped, lemma_unmapped, null_before,
};
use super::{
    Cond, Lower, Nulls, fields_in, has_null, holds_of, is_condition, is_field, is_minus_zero,
    is_null, is_remainder, literal_of, mirrored, nulls_in, numbers_in_order, reads_a_field,
    reads_a_sure_field, truth, without_plus,
};
#[cfg(verus_keep_ghost)]
use super::{asked_of, renamed, truth_of};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    another_in_a_list, anywhere, boxed_run, is_order, is_twice, mapped_in, of_condition, of_values,
    order_of, planned_null, text_of_sign, twice_box, unordered, unplussed,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{has_null as nulls_within, is_condition as is_truth};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{are_picks, literal_in, names_a_field, reads};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, asked, column_of, is_mapped, read_as};
#[cfg(verus_keep_ghost)]
use crate::eql::value::of_a_kind;
use crate::eql::value::{Literal, Reading};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate};
use crate::index::{Order, Val, equal, ordered, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Stands, all_stand, beside, itself, stands};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_literal_tells, true_when};
use crate::words::Truth;
use opentide_eql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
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
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                node.says matches Says::Compare(l, s, o) && *l == *left && s == sign && *o == *right
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    pub(super) fn comparison(&mut self, left: &Expr, sign: Sign, right: &Expr) -> Cond {
        // `5 < n` is `n > 5`.
        if reads_a_field(right) && !reads_a_field(left) {
            let r = self.sided(right, mirrored(sign), left);
            proof! { lemma_as_written(*old(self), r, *left, sign, *right, *right, meaning::conditions::mirrored(sign), *left); }
            r
        } else {
            let r = self.sided(left, sign, right);
            proof! { lemma_as_written(*old(self), r, *left, sign, *right, *left, sign, *right); }
            r
        }
    }

    /// The same with the field on the left, where one side alone reads one.
    #[verus_spec(r =>
        requires
            names_a_field(*right) ==> names_a_field(*left),
        ensures
            followed(*old(self), *final(self)),
            sides(*old(self), r, *left, sign, *right),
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
        let r = self.values(left, sign, right, null);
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
    fn values(&mut self, left: &Expr, sign: Sign, right: &Expr, null: bool) -> Cond {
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
            // A text and a number are in no order, and are not unequal either.
            if !a.is_like(b) && !matches!(&a, Literal::Null) && !matches!(b, Literal::Null) {
                self.unasked(left);
                self.unasked(right);
                let r = Cond::none();
                proof! { lemma_unlike_answer(*old(self), r, *left, sign, *right); }
                return r;
            }
        }
        if matches!(literal, Some(Literal::Null)) {
            // An order of arithmetic with `null`, or with an optional field
            // beside another, is not followed, but of what is only a remainder
            // of `null`, or reads no field.
            if ordering
                && !matches!(nulls_in(left), Nulls::None)
                && !(is_null(left) && (is_remainder(left) || !reads_a_field(left)))
            {
                let r = self.not_followed(left, right, sign);
                proof! { lemma_values_box(*old(self), r, *left, sign, *right); }
                return r;
            }
            proof! { lemma_followable_null(*old(self), *left, sign, *right); }
            return self.with_null(left, sign, right);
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
        proof! { assert(!unordered(*left, sign)); }
        let nulls = nulls_in(left);
        match &nulls {
            Nulls::Literal => {
                let r = self.not_followed(left, right, sign);
                proof! { lemma_values_box(*old(self), r, *left, sign, *right); }
                return r;
            }
            Nulls::Field(_) => {
                proof! { lemma_two_read(*left); }
                return self.around_null(&nulls, left, right, sign);
            }
            Nulls::None => {}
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
        proof! { lemma_followable(*old(self), *left, sign, *right); }
        self.compared(left, right, sign, literal)
    }

    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            !nulls_within(*right),
            literal is Some <==> literal_in(*right) is Some,
            literal matches Some(l) ==> literal_in(*right) == Some(l.means()),
            followable(*old(self), *left, sign, *right),
            !unordered(*left, sign),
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
        match self.taken_over(left, sign, right, literal.as_ref()) {
            Some(Over::Compared(of, sign, to)) => return self.compared(of, right, sign, Some(to)),
            Some(Over::Unsaid) => return self.not_followed(left, right, sign),
            None => {}
        }
        let Some(literal) = literal else {
            return self.beside_constant(left, right, sign);
        };
        let kind = self.kind(left);
        if is_minus_zero(&literal) && is_field(left) && kind == Kind::Unknown {
            return self.not_followed(left, right, sign);
        }
        let literal = if is_field(left) {
            as_indexed(kind, literal)
        } else {
            literal
        };
        // Beside a whole number of the index -0.0 is 0, and beside a `float` a number just
        // below 0 is -0.0.
        let minus = is_minus_zero(&literal);
        let literal = if minus {
            Literal::Real(0.0, "0.0".to_owned())
        } else {
            literal
        };
        self.start(!is_field(left));
        self.reads.signs = literal.is_zero();
        let Number {
            val: of,
            sign: zeros,
        } = self.number(left);
        // Of what is computed and of a literal of another type, neither `==`
        // nor `!=` is true.
        if !reads_a_field(left) && literal_of(left).is_none() && of_other_kinds(of.ty, literal.ty())
        {
            return self.not_followed(left, right, sign);
        }
        let readings = self.readings(&of, &literal);
        if matches!(sign, Sign::Eq | Sign::Ne) {
            let is = equal(&of, &literal, readings);
            let holds = match zeros {
                Some(zeros) => Predicate::all(vec![is, signed(zeros, minus)]),
                None if minus => self.never(left),
                None => is,
            };
            let is = self.answered(holds, false);
            return Self::turned(is, sign == Sign::Ne);
        }
        // Java puts minus zero before zero, and a module takes them for one.
        let parted = matches!(
            (sign, minus),
            (Sign::Lt | Sign::Ge, false) | (Sign::Le | Sign::Gt, true)
        );
        let below = matches!(sign, Sign::Lt | Sign::Le);
        let zeros = zeros.filter(|_| parted);
        let order = match (parted, below) {
            (false, _) => order(sign),
            (true, true) if zeros.is_some() => Order::Le,
            (true, true) => Order::Lt,
            (true, false) => Order::Ge,
        };
        let version = self.unknown("version", None);
        let is = ordered(&of, order, &literal, readings, &version);
        let holds = match zeros {
            Some(zeros) => Predicate::all(vec![is, signed(zeros, below)]),
            None => is,
        };
        let of = self.answered(holds, true);
        self.of_constants(of, &[left, right], false)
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

    /// False where an index has a field that it names, and no answer else.
    #[verus_spec(r =>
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
        let has = if reads_a_sure_field(of) {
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
        };
        let r = Cond {
            holds,
            has,
            safe: true,
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, falsely(q, *of)) by {
                assert(self.fits(q, w, at));
                if anywhere(*of, is_sure()) {
                    lemma_sure_mapped(q, *of);
                }
            }
        }
        r
    }

    /// A comparison with what the query computes from literals.
    // unproved(pending #5241)
    fn beside_constant(&mut self, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        // The index reads it as a `float`, and Elasticsearch takes a sign over.
        let rounded = is_field(unsigned(left)) && self.kind(left) == Kind::Float;
        let turned = matches!(left.says, Says::Signed { minus: true, .. });
        let turned = turned && !is_above_zero(right, false);
        if (rounded || turned) && self.kind(right) != Kind::Whole {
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
}

verus! {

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
        meaning::conditions::comparison(q, whole, node) == if names_a_field(b) && !names_a_field(a) {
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
            old.fits(q, w, at) ==> answers(w, r, at, Some(asked(q, text_of_sign(sign), old.asking))),
    ensures
        sides(old, r, left, sign, right),
{
    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right))]
        joins(node, left, right) && node.at == old.asking && old.fits(q, w, at) && old.merged.is_of(
            whole,
        ) implies answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right)) by {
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
        ) implies answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right)) by {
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
        ) implies answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right)) by {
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
        ) implies answers(w, r, at, meaning::conditions::sided(q, whole, node, left, sign, right)) by {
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

/// The word `null` is planned as `null`, and no other literal is.
proof fn lemma_null_written(of: Expr)
    ensures
        literal_in(of) matches Some(w) ==> (planned_null(of) <==> w is Null),
        literal_in(of) matches Some(w) ==> (w is Null <==> of.says is Null),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_null_written(*x);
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
proof fn lemma_values_box(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !unordered(left, sign),
        !names_a_field(right),
        meaning::conditions::run_with_null(left) && (planned_null(right) ==> is_order(sign))
            || meaning::conditions::optional_among(left) && is_order(sign) && planned_null(right),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(w, r, at, Some(asked(q, text_of_sign(sign), old.asking))),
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
        forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger old.fits(q, w, at), old.merged.is_of(whole)]
            old.fits(q, w, at) && old.merged.is_of(whole) ==> !twice_box(q, whole, left, sign, right),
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
            old.fits(q, w, at) ==> answers(w, r, at, Some(asked(q, text_of_sign(sign), old.asking))),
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
            old.fits(q, w, at) ==> answers(w, r, at, Some(asked(q, text_of_sign(sign), old.asking))),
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
