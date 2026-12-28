//! Comparisons of a side with a number, a text or a truth.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::connected::answers;
use super::kinds::{Kind, Over, as_indexed, has_connective, is_above_zero, unsigned};
use super::script::{Number, signed};
use super::{
    Cond, Lower, Nulls, has_null, holds_of, is_condition, is_field, is_minus_zero, is_null,
    is_remainder, literal_of, mirrored, nulls_in, numbers_in_order, reads_a_field, truth,
    without_plus,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{has_null as nulls_within, is_condition as is_truth};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{is_order, order_of};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::literal_in;
use crate::eql::value::{Literal, Reading};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate};
use crate::index::{Order, Val, equal, ordered, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Stands, all_stand, beside, itself, stands};
use crate::words::Truth;
use opentide_eql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

/// Whether both types are known and only one is of numbers, of texts or of
/// truth values. A field whose type nobody gave may be of any.
// unproved(pending #5241)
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

impl Lower<'_> {
    // unproved(pending #5241)
    #[verus_verify(external_body)]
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
        let (left, right, sign) = if reads_a_field(right) && !reads_a_field(left) {
            (right, left, mirrored(sign))
        } else {
            (left, right, sign)
        };
        if reads_a_field(right) {
            // Elasticsearch refuses a comparison of two fields.
            return self.not_followed(left, right, sign);
        }
        // A function of `null` may give `null` or a value: a box says which.
        let null = is_null(right);
        if !null && has_null(right) {
            return self.not_followed(left, right, sign);
        }
        let literal = if null {
            Some(Literal::Null)
        } else {
            literal_of(right)
        };
        if is_condition(left) {
            return self.condition_beside(left, sign, right);
        }
        if is_condition(right) {
            return self.condition_beside(right, mirrored(sign), left);
        }
        if let (Some(a), Some(b)) = (literal_of(left), &literal)
            && let Some(order) = numbers_in_order(&a, b)
        {
            return Cond::sure(Predicate::literal(truth(holds_of(sign, order))));
        }
        // A text and a number are in no order, and are not unequal either.
        if let (Some(a), Some(b)) = (literal_of(left), &literal)
            && !a.is_like(b)
            && !matches!((&a, b), (Literal::Null, _) | (_, Literal::Null))
        {
            self.unasked(left);
            self.unasked(right);
            return Cond::none();
        }
        if literal == Some(Literal::Null) {
            return self.with_null(left, sign, right);
        }
        // Of a sum with `null` in it, the planner solves for the field, so it
        // is not before or after anything only where it reads none.
        if is_null(left) && !matches!(sign, Sign::Eq | Sign::Ne) {
            if !reads_a_field(left) {
                self.unasked(right);
                return Cond::none();
            }
            // A remainder is not solved: it is false of a field an index has.
            if is_remainder(left) {
                self.unasked(right);
                return self.never_ordered(left);
            }
        }
        let nulls = nulls_in(left);
        if !matches!(nulls, Nulls::None) {
            return self.around_null(&nulls, left, right, sign);
        }
        // Another `==` may make a list of it.
        if matches!(sign, Sign::Eq | Sign::Ne)
            && (self.merged.twice.iter()).any(|one| one.same(without_plus(left)))
            && self.is_another_in_a_list(left, right)
        {
            return self.not_followed(left, right, sign);
        }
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

    /// A condition beside what is no field: a box, but beside `true`, `false`
    /// and `null`.
    // unproved(pending #5241)
    fn condition_beside(&mut self, condition: &Expr, sign: Sign, other: &Expr) -> Cond {
        let literal = literal_of(other).filter(|_| !is_condition(other));
        let equality = matches!(sign, Sign::Eq | Sign::Ne);
        match literal {
            Some(literal) if equality => self.against_truth(condition, &literal, sign == Sign::Ne),
            // An `and` or an `or` that Elasticsearch knows when it plans makes
            // the whole one known.
            Some(Literal::Null) if !(reads_a_field(condition) && has_connective(condition)) => {
                self.with_null(condition, sign, other)
            }
            _ => self.not_followed(condition, other, sign),
        }
    }

    /// False where an index has a field that it names, and no answer else.
    // unproved(pending #5241)
    fn never_ordered(&mut self, of: &Expr) -> Cond {
        self.start(true);
        self.value(of);
        self.answered(Predicate::literal(Truth::False), true)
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
