//! Comparisons with `null`, of a condition, and of what reads no field.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::connected::answers;
use super::kinds::{factor, has_comparison, has_connective, is_zero};
use super::{
    Cond, Left, Lower, Nulls, constant, fields_in, has_null, is_field, is_one_text, literal_of,
    nulls_in, reads_a_field,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    has_null as nulls_within, is_condition as is_truth, is_order, of_condition,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{literal_in, names_a_field};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::Predicate;
use crate::index::{any_of, negated};
use crate::words::Truth;
use opentide_eql::reading::{Calc, Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

impl Lower<'_> {
    /// A sum with `null` in it, or with an optional field beside another. The
    /// planner solves it for the other field, and what comes of that is not
    /// followed.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            names_a_field(*left),
            !names_a_field(*right),
            !nulls_within(*right),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    pub(super) fn around_null(
        &mut self,
        nulls: &Nulls,
        left: &Expr,
        right: &Expr,
        sign: Sign,
    ) -> Cond {
        let boxed = self.not_followed(left, right, sign);
        let Nulls::Field(name) = nulls else {
            return boxed;
        };
        let literal = literal_of(right);
        let of = self.compared(left, right, sign, literal);
        let there = Predicate::all(vec![
            Predicate::present(self.column(name)),
            of.holds.again(),
        ]);
        let holds = self.by_mapping(name, of.holds, boxed.holds);
        // An event that has the field is in an index.
        Cond::sure(any_of(vec![there, holds]))
    }

    /// The same condition where what it asks reads no field: it has no answer
    /// where one of these is null, nor where it does not hold and is asked of a
    /// list with `null` in it.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
    )]
    pub(super) fn of_constants(&mut self, cond: Cond, of: &[&Expr], null: bool) -> Cond {
        if of.iter().any(|node| reads_a_field(node)) {
            return cond;
        }
        let mut has = Vec::new();
        for node in of {
            match literal_of(node) {
                Some(Literal::Null) => return Cond::none(),
                Some(_) => {}
                None => has.push(Predicate::settle(Predicate::present(self.value(node).term))),
            }
        }
        let holds = Predicate::settle(cond.holds);
        if null {
            has.push(holds.again());
        }
        Cond {
            holds,
            has: (!has.is_empty()).then(|| Predicate::all(has)),
            safe: true,
        }
    }

    /// `x == null` asks whether `x` has no value and `x != null` whether it has one.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            null.says is Null,
            !is_truth(*of),
            followable(*old(self), *of, sign, *null),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *of, sign, *null),
    )]
    pub(super) fn with_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !matches!(sign, Sign::Eq | Sign::Ne) {
            return self.before_null(of, sign, null);
        }
        let negate = sign == Sign::Ne;
        if is_field(of) {
            let has = Predicate::present(self.value(of).term);
            return Cond::sure(if negate { has } else { Predicate::not(has) });
        }
        // A script gives null for a missing field, and where it computes none.
        let mut none = Vec::new();
        for (name, _) in fields_in(of) {
            none.push(Predicate::not(Predicate::present(self.column(&name))));
        }
        self.start(true);
        let computed = Predicate::not(Predicate::present(self.value(of).term));
        none.push(self.answered(computed, false).holds);
        let is = any_of(none);
        Cond::sure(if negate { negated(is) } else { is })
    }

    /// `x < null` and its like ask of a field whether it has a value, for the
    /// index is asked for a range without an end. Elasticsearch takes the whole
    /// numbers of a sum to the other side first, and fails the query where it
    /// would take a factor there. What else is computed is not before or after
    /// `null`.
    // unproved(pending #5241)
    fn before_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !reads_a_field(of) {
            self.unasked(of);
            return Cond::none();
        }
        // A sum with an optional field beside another goes by the mapping.
        if matches!(nulls_in(of), Nulls::Field(_)) {
            return self.not_followed(of, null, sign);
        }
        let left = self.moved(Left::One(of));
        if let Left::One(one) = left
            && let Some(field) = self.asked_field(one, Ty::Text)
        {
            if !is_field(of) {
                self.unasked(of);
            }
            self.start(false);
            let has = Predicate::present(self.value(field).term);
            return self.answered(has, true);
        }
        // Of `string(f)` it goes by the type of `f`.
        let open = matches!(left, Left::One(one) if self.asked_field(one, Ty::Unknown).is_some());
        if open || self.fails_with_null(left) {
            return self.not_followed(of, null, sign);
        }
        self.unasked(of);
        self.start(true);
        self.value(of);
        self.answered(Predicate::literal(Truth::False), true)
    }

    /// The field that the index is asked about, where an expression is one: also
    /// `+f`, and `string(f)` of a field of one type.
    // unproved(pending #5241)
    fn asked_field<'e>(&self, node: &'e Expr, texts: Ty) -> Option<&'e Expr> {
        match &node.says {
            Says::Field { .. } | Says::Unnamed(_) => Some(node),
            Says::Signed { minus: false, of } => self.asked_field(of, texts),
            Says::Call { name, args, .. } if name == "string" => match args.as_slice() {
                [only] => self.asked_field(only, texts).filter(
                    |f| matches!(&f.says, Says::Field { name, .. } if self.ty(name) == texts),
                ),
                _ => None,
            },
            _ => None,
        }
    }

    /// What is left of a side compared with `null` once Elasticsearch has taken
    /// the whole numbers it adds or takes away to the other side.
    // unproved(pending #5241)
    fn moved<'e>(&self, left: Left<'e>) -> Left<'e> {
        match left {
            Left::One(node) => match &node.says {
                Says::Signed { of, .. } if self.asked_field(node, Ty::Text).is_none() => {
                    self.moved(Left::One(of))
                }
                Says::Math(first, rest) => self.moved(Left::Run(first, rest)),
                Says::Call { name, args, .. }
                    if (name == "add" || name == "subtract") && !self.double_typed(node) =>
                {
                    match args.as_slice() {
                        [a, b] if !reads_a_field(b) => self.moved(Left::One(a)),
                        [a, b] if !reads_a_field(a) => self.moved(Left::One(b)),
                        _ => left,
                    }
                }
                _ => left,
            },
            Left::Run(first, rest) => match rest.split_last() {
                None => self.moved(Left::One(first)),
                Some(((Calc::Add | Calc::Subtract, last), before))
                    if !self.double_run(first, rest) =>
                {
                    if !reads_a_field(last) {
                        self.moved(Left::Run(first, before))
                    } else if constant(Left::Run(first, before)) {
                        self.moved(Left::One(last))
                    } else {
                        left
                    }
                }
                Some(_) => left,
            },
        }
    }

    /// Whether Elasticsearch would take a factor of it to the other side.
    // unproved(pending #5241)
    fn fails_with_null(&self, left: Left<'_>) -> bool {
        match left {
            Left::Run(first, rest) => rest.split_last().is_some_and(|((calc, last), before)| {
                self.moves_factor(*calc, Left::Run(first, before), last)
            }),
            Left::One(node) => match &node.says {
                Says::Call { name, args, .. } => match (factor(name), args.as_slice()) {
                    (Some(calc), [a, b]) => self.moves_factor(calc, Left::One(a), b),
                    _ => false,
                },
                _ => false,
            },
        }
    }

    /// Whether one operator has a factor that Elasticsearch takes over: a whole
    /// number that is not 0, and of `/` only where the quotient is no whole one.
    // unproved(pending #5241)
    fn moves_factor(&self, calc: Calc, first: Left<'_>, next: &Expr) -> bool {
        let rational = match first {
            Left::One(node) => self.double_typed(node),
            Left::Run(first, rest) => self.double_run(first, rest),
        };
        let double = rational || self.double_typed(next);
        if !reads_a_field(next) {
            let whole = !self.double_typed(next) && !is_zero(next);
            match calc {
                Calc::Multiply => whole,
                Calc::Divide => whole && double,
                _ => false,
            }
        } else if constant(first) {
            let zero = matches!(first, Left::One(node) | Left::Run(node, []) if is_zero(node));
            match calc {
                Calc::Multiply => !rational && !zero,
                Calc::Divide => !rational && double,
                _ => false,
            }
        } else {
            false
        }
    }

    /// A condition compared with a literal.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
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
    )]
    pub(super) fn against_truth(&mut self, node: &Expr, literal: &Literal, negate: bool) -> Cond {
        let at = node.at;
        // Whether it computes a truth that is not another's turned around, from
        // parts without `null`, comparisons and connectives.
        let plain = match &node.says {
            Says::Call { .. } => true,
            Says::Compare(_, sign, _) => *sign != Sign::Ne,
            Says::Among { negated, .. } => !negated,
            _ => false,
        } && !node
            .parts()
            .into_iter()
            .any(|part| has_null(part) || has_comparison(part) || has_connective(part));
        let whether = match literal {
            Literal::Bool(whether) => *whether,
            Literal::Null if plain => {
                // It is null where a field it reads has no value; but `==` is
                // false, not null, where no index has the field.
                let definite = match &node.says {
                    Says::Compare(_, sign, _) => *sign == Sign::Eq,
                    Says::Among { how, values, .. } => is_one_text(*how, values),
                    _ => false,
                };
                let mut each = Vec::new();
                for (name, optional) in fields_in(node) {
                    let lacks = Predicate::not(Predicate::present(self.column(&name)));
                    each.push(if definite && optional {
                        Predicate::all(vec![lacks, self.mapped(&[name])])
                    } else {
                        lacks
                    });
                }
                let is = any_of(each);
                return Cond::sure(if negate { negated(is) } else { is });
            }
            _ => {
                let asking = self.asking;
                self.condition(node);
                self.asking = asking;
                let operator = if negate { "!=" } else { "==" };
                return Cond::sure(self.boxed_part(operator));
            }
        };
        let of = self.condition(node);
        // A node of its own, since the comparison has another place.
        let holds = Predicate::settle(self.placed(of.holds, at));
        if matches!(node.says, Says::And(_)) {
            // Without an answer to one of its parts there is none to the whole.
            return Cond {
                holds: if whether == negate {
                    negated(holds)
                } else {
                    holds
                },
                has: of.has,
                safe: false,
            };
        }
        // Without an answer it is neither, so `== false` does not hold.
        let is = if whether {
            Cond {
                holds,
                has: of.has,
                safe: of.safe,
            }
            .selects()
        } else {
            Cond {
                holds: negated(holds),
                safe: of.has.is_none(),
                has: of.has,
            }
            .selects()
        };
        Cond::sure(if negate { negated(is) } else { is })
    }
}

verus! {

/// `!=` or `==`.
pub(super) open spec fn sign_of(negate: bool) -> Sign {
    if negate {
        Sign::Ne
    } else {
        Sign::Eq
    }
}

} // verus!
