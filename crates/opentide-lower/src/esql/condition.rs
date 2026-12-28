//! Conditions: the connectives, `IN`, `IS NULL`, and what one `AND` or `OR`
//! says of the comparisons in it.
//!
//! Verus: pending #5242

use std::cmp::Ordering;

use opentide_esql::reading::{Compare, Expr, Says};
use opentide_mir::Kind as Is;

use super::compared::equal;
#[cfg(verus_keep_ghost)]
use super::condition_proof::{
    lemma_stays_literal, lemma_stays_not, lemma_stays_present, lemma_stays_test,
    lemma_stays_truth_of, lemma_truth_as_value, lemma_truth_dressed, lemma_truth_is_null,
    lemma_truth_matched, lemma_truth_negated, lemma_truth_same,
};
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{keeps, truth_of};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::same::same;
use super::value::Val;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Op, Predicate, Term, Why, copy, under};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
use crate::words::{Elements, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

/// A literal, as far as one follows another.
#[derive(PartialEq, PartialOrd)]
enum Written {
    Text(String),
    Number(f64),
}

#[verus_verify]
impl Lower<'_> {
    /// An expression as a condition.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            truth_of(*old(self), r, *expr, stands),
    )]
    pub(super) fn condition(&mut self, expr: &Expr, stands: Stands) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost whole = stands;
        }
        let under_not = stands.under_not;
        // Only the condition right under a `NOT` stands there.
        let stands = Stands {
            choosing: stands.choosing,
            several: stands.several,
            under_not: false,
        };
        let of = match &expr.says {
            Says::All(parts) => {
                let of = self.joined(expr, parts, true, stands);
                proof! { lemma_truth_same(before, of, *expr, stands, whole); }
                of
            }
            Says::Any(parts) => {
                let of = self.joined(expr, parts, false, stands);
                proof! { lemma_truth_same(before, of, *expr, stands, whole); }
                of
            }
            Says::Not(part) => {
                let of = self.negated(part, stands);
                proof! {
                    assert(truth_of(before, of, *expr, Stands { under_not: false, ..stands }));
                    lemma_truth_same(before, of, *expr, stands, whole);
                }
                of
            }
            Says::Compare(operator, left, right) => {
                self.comparison(expr, *operator, left, right, under_not, stands)
            }
            Says::In(..) | Says::InQuery(..) | Says::InTuples(..) => {
                self.one_of(expr, under_not, stands)
            }
            Says::IsNull(operand, not) => {
                let of = self.value(operand, stands);
                proof_decl! { let ghost asked = of; }
                let there = Predicate::present(of.term);
                proof_decl! { let ghost present = there; }
                let of = if *not { there } else { Predicate::not(there) };
                proof! {
                    lemma_truth_is_null(before, asked, present, of, *expr, **operand, *not, stands, whole);
                }
                of
            }
            Says::Like(like) => self.like(expr, like, under_not, stands),
            Says::Match(field, query) => {
                let of = self.matches(field, query, false, stands);
                proof! { lemma_truth_matched(before, of, *expr, **field, **query, stands, whole); }
                of
            }
            _ => {
                let of = self.value(expr, stands);
                proof_decl! { let ghost asked = of; }
                let of = as_condition(of);
                proof! { lemma_truth_as_value(before, asked, of, *expr, stands, whole); }
                of
            }
        };
        proof_decl! { let ghost made = of; }
        let of = of.at(self.s.place(expr.at), self.s.via());
        proof! { lemma_truth_dressed(before, of, made, *expr, whole); }
        of
    }

    /// `AND` and `OR` of a chain.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            (if and {
                    expr.says matches Says::All(list) && list@ == parts@
                } else {
                    expr.says matches Says::Any(list) && list@ == parts@
                }) && !stands.under_not ==> truth_of(*old(self), r, *expr, stands),
    )]
    fn joined(&mut self, expr: &Expr, parts: &[Expr], and: bool, stands: Stands) -> Predicate {
        let mut read = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            let among = Stands {
                choosing: stands.choosing,
                several: !and && self.shares(&parts[i], parts),
                under_not: false,
            };
            read.push(self.condition(&parts[i], among));
            i += 1;
        }
        if !and {
            return Predicate::some_of(read);
        }
        let null = stands.choosing && has_null(parts);
        let all = Predicate::all(read).at(self.s.place(expr.at), self.s.via());
        if null {
            // The engine takes this for null, whatever the others are.
            let either = Predicate::some_of(vec![all, Predicate::literal(Truth::True)]);
            Predicate::all(vec![either, Predicate::literal(Truth::Unknown)])
        } else if self.contradict(parts) {
            // Also where an operand is missing.
            Predicate::all(vec![all, Predicate::literal(Truth::False)])
        } else {
            all
        }
    }

    /// `NOT` of a condition. The engine turns `NOT a == b` into `a != b` first.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|whole: Expr|
                    (whole.says matches Says::Not(x) && *x == *of) ==> #[trigger] truth_of(*old(self), r, whole, Stands { under_not: false, ..stands }),
    )]
    fn negated(&mut self, of: &Expr, stands: Stands) -> Predicate {
        let under = Stands {
            choosing: stands.choosing,
            several: stands.several,
            under_not: true,
        };
        proof_decl! { let ghost before = *self; }
        let asked = self.condition(of, under);
        proof_decl! { let ghost given = asked; }
        let r = Predicate::not(asked);
        proof! { lemma_truth_negated(before, r, given, *of, stands); }
        r
    }

    /// Whether a part of an `OR` tests a casing for one text and another part
    /// tests it for another: the engine makes one `IN` of the two
    /// (`CombineDisjunctions.java`), and computes the casing.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn shares(&self, part: &Expr, parts: &[Expr]) -> bool {
        let Some((own, text)) = self.tested(part) else {
            return false;
        };
        if text.len() != 1 {
            return false;
        }
        let mut i = 0;
        while i < parts.len() {
            if let Some((other, texts)) = self.tested(&parts[i])
                && same(self.text, own, other)
                && has_other(&texts, &text[0])
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// What a part asks of an operand: it, the operator and the literal.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn asks<'a>(&self, part: &'a Expr) -> Option<(&'a Expr, Compare, Written)> {
        let (of, operator, literal) = against(part)?;
        let written = match (self.string(literal), &literal.says) {
            (Some(text), _) => Written::Text(text),
            (None, Says::Bool(of)) => Written::Text(truth_written(*of)),
            _ => Written::Number(number_of(literal)?),
        };
        Some((of, operator, written))
    }

    /// Whether the parts of an `AND` ask one operand for two values, or for one
    /// that another part rules out. The engine sees that without reading a row,
    /// so a missing operand gives false too.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn contradict(&self, parts: &[Expr]) -> bool {
        let mut asked: Vec<(&Expr, Compare, Written)> = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            if let Some(of) = self.asks(&parts[i]) {
                asked.push(of);
            }
            i += 1;
        }
        let mut i = 0;
        while i < asked.len() {
            if matches!(asked[i].1, Compare::Eq) && ruled_out(self.text, &asked[i], &asked) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// `IN`, with its values, a query or tuples.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            (expr.says is In || expr.says is InQuery || expr.says is InTuples) ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    fn one_of(&mut self, expr: &Expr, under_not: bool, stands: Stands) -> Predicate {
        match &expr.says {
            Says::InTuples(left, negated) => {
                let mut args = Vec::new();
                let mut i = 0;
                while i < left.len() {
                    args.push(Argument::Of(self.value(&left[i], stands).term));
                    i += 1;
                }
                let of = Boxed::new("IN", Why::Unsupported, args);
                let place = self.s.place(expr.at);
                let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
                negated_if(*negated, of)
            }
            Says::InQuery(left, negated, sub) => {
                let left = self.value(left, stands);
                let of = self.in_subquery(left, sub);
                negated_if(*negated, of)
            }
            Says::In(left, negated, parts) => {
                // One of one text is `==`.
                if let Some((read, lower, says)) = self.one_text_in_case(left, parts, stands) {
                    return self.equal_in_case(read, lower, &says, *negated, under_not, stands);
                }
                let left = self.value(left, stands);
                let values = self.values(parts, stands);
                let of = equal(left, values);
                if *negated { of.negated() } else { of }
            }
            _ => {
                let of = self.value(expr, stands);
                as_condition(of)
            }
        }
    }

    /// What a call of `TO_LOWER` or `TO_UPPER` reads, where an `IN` of it has
    /// one value, a text.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn one_text_in_case<'e>(
        &self,
        of: &'e Expr,
        values: &[Expr],
        stands: Stands,
    ) -> Option<(&'e Expr, bool, String)> {
        if values.len() != 1 || stands.several {
            return None;
        }
        let (read, lower) = self.cased(of)?;
        Some((read, lower, self.string(&values[0])?))
    }
}

/// A predicate, or its `not`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: opentide_semantics::truth::Truth|
            #[trigger] stays_truth(w, of, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
)]
pub(super) fn negated_if(negated: bool, of: Predicate) -> Predicate {
    proof_decl! { let ghost given = of; }
    let r = if negated { Predicate::not(of) } else { of };
    proof! {
        assert forall|w: World, at: Scope, t: opentide_semantics::truth::Truth|
            #[trigger] stays_truth(w, given, at, t) implies stays_truth(w, r, at, meaning::negate_if(negated, t)) by {
            if negated {
                lemma_stays_not(w, r, given, at, t);
            }
        }
    }
    r
}

/// Whether one of the parts is `null`.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < parts@.len() && (#[trigger] parts@[i]).says is Null,
)]
fn has_null(parts: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] parts@[j]).says is Null),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        if matches!(parts[i].says, Says::Null) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether an expression is a literal of a comparison.
// unproved(pending #5242)
fn is_literal(of: &Expr) -> bool {
    matches!(
        of.says,
        Says::Text(_) | Says::Number(_) | Says::Bool(_) | Says::Minus(_)
    ) && !of.has_name
}

/// The operand, the operator and the literal of a comparison with one.
// unproved(pending #5242)
fn against(expr: &Expr) -> Option<(&Expr, Compare, &Expr)> {
    let Says::Compare(operator, left, right) = &expr.says else {
        return None;
    };
    match (is_literal(left), is_literal(right)) {
        (false, true) => Some((left, *operator, right)),
        (true, false) => Some((right, turned(*operator), left)),
        _ => None,
    }
}

/// The operator of the same comparison from the other side.
#[verus_spec(r =>
    ensures
        r == meaning::turned(operator),
)]
pub(super) fn turned(operator: Compare) -> Compare {
    match operator {
        Compare::Lt => Compare::Gt,
        Compare::Le => Compare::Ge,
        Compare::Gt => Compare::Lt,
        Compare::Ge => Compare::Le,
        Compare::Eq => Compare::Eq,
        Compare::Ne => Compare::Ne,
    }
}

/// Whether one of some texts is not this one.
// unproved(pending #5242)
fn has_other(texts: &[String], text: &str) -> bool {
    let mut i = 0;
    while i < texts.len() {
        if texts[i] != text {
            return true;
        }
        i += 1;
    }
    false
}

/// `true` or `false`, as a literal that others follow.
// unproved(pending #5242)
fn truth_written(of: bool) -> String {
    String::from(if of { "true" } else { "false" })
}

/// The number a literal writes, with its signs.
// unproved(pending #5242)
fn number_of(literal: &Expr) -> Option<f64> {
    match &literal.says {
        Says::Number(written) => number_written(written),
        Says::Minus(of) => Some(-number_of(of)?),
        _ => None,
    }
}

/// The number a text writes.
fn number_written(text: &str) -> Option<f64> {
    text.parse().ok()
}

/// How one literal stands to another.
fn order_of(value: &Written, limit: &Written) -> Option<Ordering> {
    value.partial_cmp(limit)
}

/// Whether a value that compares so with a limit fails the comparison.
// unproved(pending #5242)
fn fails(operator: Compare, order: Ordering) -> bool {
    match operator {
        Compare::Eq => !matches!(order, Ordering::Equal),
        Compare::Lt => !matches!(order, Ordering::Less),
        Compare::Le => matches!(order, Ordering::Greater),
        Compare::Gt => !matches!(order, Ordering::Greater),
        Compare::Ge => matches!(order, Ordering::Less),
        Compare::Ne => false,
    }
}

/// Whether some part rules out the value that one asks its operand for.
// unproved(pending #5242)
fn ruled_out(
    text: &str,
    asked_for: &(&Expr, Compare, Written),
    all: &[(&Expr, Compare, Written)],
) -> bool {
    let mut i = 0;
    while i < all.len() {
        if same(text, asked_for.0, all[i].0)
            && let Some(order) = order_of(&asked_for.2, &all[i].2)
            && fails(all[i].1, order)
        {
            return true;
        }
        i += 1;
    }
    false
}

/// The predicate a term is, where it is one.
// unproved(pending #5242): the proof needs that the definition reads the term,
// which no contract of `value` says.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, p, at, meaning::as_truth(v))]
            stays_worth(w, *term, at, v) ==> stays_truth(w, p, at, meaning::as_truth(v)),
)]
fn unwrapped(term: &Term) -> Option<Predicate> {
    let of = under(term.draft(), "bool")?;
    Some(Predicate::from_json(copy(of)))
}

/// The predicate of a constant, where a term is one: `true` and `false`, and
/// unknown for any other.
// unproved(pending #5242): the proof needs that the definition reads the term,
// which no contract of `value` says.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, p, at, meaning::as_truth(v))]
            stays_worth(w, *term, at, v) ==> stays_truth(w, p, at, meaning::as_truth(v)),
)]
fn constant_condition(term: &Term) -> Option<Predicate> {
    let (json, None) = term.as_constant()? else {
        return None;
    };
    Some(Predicate::literal(match json.kind {
        Is::Bool(true) => Truth::True,
        Is::Bool(false) => Truth::False,
        _ => Truth::Unknown,
    }))
}

/// A value as a condition: only `true` is one. The value is a boolean, a null or
/// a list.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            stays_worth(w, of.term, at, v) && (of.one ==> !(v is List))
                && (one(v) is Bool || one(v) is Missing || one(v) is List)
                ==> stays_truth(w, r, at, meaning::as_truth(v)),
)]
fn as_condition(of: Val) -> Predicate {
    proof_decl! { let ghost given = of; }
    if let Some(of) = unwrapped(&of.term) {
        return of;
    }
    if let Some(of) = constant_condition(&of.term) {
        return of;
    }
    if of.one {
        let r = Predicate::truth(of.term);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
                stays_worth(w, given.term, at, v) implies stays_truth(w, r, at, meaning::as_truth(v)) by {
                lemma_stays_truth_of(w, r, given.term, at, v);
            }
        }
        return r;
    }
    let yes = Term::constant(Constant::Bool(true));
    proof_decl! { let ghost truth = yes; }
    let values = vec![yes];
    proof! { assert(values@ =~= seq![truth]); }
    let test = Predicate::test(of.term, Op::Eq(None), values, Truth::Unknown);
    proof_decl! { let ghost first = test; }
    let r = test.elements(Elements::Single);
    proof! { lemma_stays_test(first, r, given.term, truth); }
    r
}
