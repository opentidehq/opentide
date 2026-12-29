//! Comparisons: which of two comes first, and whether a value is one of some
//! others, each read as the types of both say.
//!
//! Verus: pending #5242

use std::net::Ipv4Addr;

use opentide_esql::reading::{Compare, Expr};
use opentide_mir::Kind as Is;

#[cfg(verus_keep_ghost)]
use super::compared_proof::{
    all_tested_as, asked, boolean_word, compared_any, equal_premise, equal_truth, held, held_each,
    is_finer, lemma_all_pairs, lemma_box_asks, lemma_equal_boxed, lemma_held_one, lemma_held_read,
    lemma_ip_worth, lemma_ordered_boxed, lemma_outright, lemma_read_beside, lemma_read_constant,
    lemma_readings_worth, lemma_same_held, lemma_same_worth, lemma_tests_say, ordered_box,
    readings_of, single_test, terms_of, tests_these, texts_read, usual_op,
};
#[cfg(verus_keep_ghost)]
use super::compared_said::{
    equal_made, finished, ipv4_pair, ipv4_text, lemma_reads_proved, lemma_sides_proved,
    lemma_truth_equal,
};
use super::condition::{negated_if, turned};
use super::expr::{Lower, Stands, pure, terms};
#[cfg(verus_keep_ghost)]
use super::fits::{compare_of, gives_converted, keeps, proved, read_as_meant, text_of, truth_of};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::same::lowered;
#[cfg(verus_keep_ghost)]
use super::value::address_of;
use super::value::{Ty, Val, address, versioned};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
use crate::texts::time::instant;
#[cfg(verus_keep_ghost)]
use crate::texts::time::instant_in;
#[cfg(verus_keep_ghost)]
use crate::told::asks;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
use crate::words::{Elements, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `==`, `!=`, `<` and the like. A literal is read as what stands beside it,
    /// and a text goes to the right of a comparison, a literal that is none
    /// after it, which turns an order round. The orders are not proved: `ordered`.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            compare_of(*expr, operator, *left, *right) && proved(*expr)
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn comparison(
        &mut self,
        expr: &Expr,
        operator: Compare,
        left: &Expr,
        right: &Expr,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost whole = Stands { under_not, ..stands };
        }
        if let Some(as_one) = self.recased(expr, operator, left, right, under_not, stands) {
            proof! {
                if compare_of(*expr, operator, *left, *right) && proved(*expr) {
                    lemma_reads_proved(*expr, operator, *left, *right);
                }
            }
            return as_one;
        }
        proof_decl! { let ghost cased = *self; }
        let a = self.value(left, stands);
        proof_decl! { let ghost after_left = *self; let ghost given_left = a; }
        let b = self.value(right, stands);
        proof_decl! { let ghost given_right = b; }
        let r = self.sides(a, b, operator);
        proof! {
            if compare_of(*expr, operator, *left, *right) && proved(*expr)
                && (operator is Eq || operator is Ne)
            {
                lemma_sides_proved(*expr, operator, *left, *right);
                lemma_truth_equal(
                    before, cased, after_left, r, *expr, operator, *left, *right, given_left,
                    given_right, stands, whole,
                );
            }
        }
        r
    }

    /// The comparison of two operands that the lowering has: a text goes to the
    /// right of one, a literal that is none after it, and `==` and `!=` are a
    /// test of one beside the other.
    #[inline(never)]
    #[verus_spec(r =>
        ensures
            (operator is Eq || operator is Ne) && !ipv4_pair(a, b) ==> finished(a, b, operator, r),
    )]
    fn sides(&self, a: Val, b: Val, operator: Compare) -> Predicate {
        let swap = (a.literal() && !b.literal()) || (a.text().is_some() && b.text().is_none());
        proof_decl! { let ghost given_left = a; let ghost given_right = b; }
        let (first, second, operator_after) = if swap {
            (b, a, turned(operator))
        } else {
            (a, b, operator)
        };
        proof_decl! { let ghost fv = first; let ghost sv = second; }
        match operator_after {
            Compare::Eq | Compare::Ne => {
                // An address that a log writes as IPv6 is the IPv4 one to the
                // engine, which holds it so: an IPv4 text is also that address as
                // IPv6.
                let mapped = match second.text() {
                    Some(text) if matches!(first.ty, Ty::Ip | Ty::Unknown) => mapped_of(text),
                    _ => None,
                };
                proof_decl! { let ghost also = mapped is Some; }
                let mut values = vec![second];
                if let Some(mapped) = mapped {
                    values.push(Val::one(Term::constant(Constant::Ip(mapped)), Ty::Ip));
                }
                proof_decl! { let ghost listed = values@; }
                let equal_to = equal(first, values);
                proof_decl! { let ghost made = equal_to; }
                let r = negated_if(matches!(operator_after, Compare::Ne), equal_to);
                proof! {
                    if !ipv4_pair(given_left, given_right) {
                        assert(!also);
                        assert(listed =~= seq![sv]);
                        assert(text_of(fv) is Some ==> text_of(sv) is Some);
                        reveal(equal_made);
                        assert(fv == if swap {
                            given_right
                        } else {
                            given_left
                        });
                        assert(sv == if swap {
                            given_left
                        } else {
                            given_right
                        });
                        assert(equal_made(given_left, given_right, operator, r, made, swap, fv, sv));
                    }
                }
                r
            }
            _ => self.ordered(first, operator_after, second),
        }
    }

    /// Which of two comes first.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    fn ordered(&self, left: Val, operator: Compare, right: Val) -> Predicate {
        if matches!(left.ty, Ty::Version) || matches!(right.ty, Ty::Version) {
            return boxed_order(operator, &left, &right);
        }
        let right = converted(&right, left.ty);
        let left = converted(&left, right.ty);
        if matches!(left.ty, Ty::Ip) && matches!(right.ty, Ty::Ip) {
            return addresses(operator, left, right);
        }
        if !matches!(left.ty, Ty::Unknown) || left.literal() {
            return test(left, op_of(operator), vec![right]);
        }
        let Some(says) = right.text() else {
            if right.literal() || !matches!(right.ty, Ty::Unknown) {
                return test(left, op_of(operator), vec![right]);
            }
            // Two addresses, or two versions, have an order of their own.
            let why = self.unknown("mapping", left.column());
            let boxed = boxed_order(operator, &left, &right);
            let plain = test(left, op_of(operator), vec![right]);
            return Predicate::open(&why, plain, boxed);
        };
        // The text is a date or an address where the field is one.
        if finer(&right) {
            return boxed_order(operator, &left, &right);
        }
        let time = instant(says).is_some();
        if time || address(says).is_some() {
            // Four numbers are a version too: where the value is no address,
            // its order goes by the mapping.
            let why = (!time && versioned(says)).then(|| self.unknown("mapping", left.column()));
            return date_or_address(left, operator, right, time, why);
        }
        if versioned(says) {
            let why = self.unknown("mapping", left.column());
            let boxed = boxed_order(operator, &left, &right);
            let plain = test(left, op_of(operator), vec![right]);
            return Predicate::open(&why, plain, boxed);
        }
        test(left, op_of(operator), vec![right])
    }
}

/// The node's operator of an order.
#[verus_verify]
#[verus_spec(r =>
    ensures
        !(operator is Eq || operator is Ne) ==> usual_op(r, meaning::test_op(operator)),
)]
fn op_of(operator: Compare) -> Op {
    match operator {
        Compare::Lt => Op::Lt,
        Compare::Le => Op::Le,
        Compare::Gt => Op::Gt,
        _ => Op::Ge,
    }
}

/// An order no node says, as a box.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, ordered_box(w.env, operator, a, b))]
            !(operator is Eq || operator is Ne) && admits(w.module, w.env) && held(w, at, *left, a)
                && held(w, at, *right, b)
                ==> stays_truth(w, r, at, ordered_box(w.env, operator, a, b)),
)]
fn boxed_order(operator: Compare, left: &Val, right: &Val) -> Predicate {
    let name = match operator {
        Compare::Lt => "<",
        Compare::Le => "<=",
        Compare::Gt => ">",
        _ => ">=",
    };
    let args = vec![left.term.again(), right.term.again()];
    proof_decl! { let ghost written = args@; }
    let asked = pure(name, args);
    proof_decl! { let ghost call_of = asked; }
    let boxed = Term::boxed(asked);
    proof_decl! { let ghost asked_of = boxed; }
    let r = Predicate::truth(boxed);
    proof! {
        reveal_strlit("<");
        reveal_strlit("<=");
        reveal_strlit(">");
        reveal_strlit(">=");
        assert forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, ordered_box(w.env, operator, a, b))]
            !(operator is Eq || operator is Ne) && admits(w.module, w.env) && held(w, at, *left, a)
                && held(w, at, *right, b) implies stays_truth(
            w,
            r,
            at,
            ordered_box(w.env, operator, a, b),
        ) by {
            assert(name@ =~= meaning::sign_of(operator));
            lemma_ordered_boxed(w, r, call_of, asked_of, written, at, name@, a, b);
        }
    }
    r
}

/// Whether an address is an IPv4 one, or what stands for no address: below
/// every IPv6 address that maps none.
// unproved(pending #5242)
fn below_ipv6(of: &Val) -> Predicate {
    let network = Val::one(Term::text("::/80"), Ty::Text);
    test(of.again(), Op::Cidr, vec![network])
}

/// Whether a value is the text of an IPv4 address.
// unproved(pending #5242)
fn is_ipv4_constant(of: &Val) -> bool {
    match of.term.as_constant() {
        Some((value, _)) => match &value.kind {
            Is::Str(text) => is_ipv4(text),
            _ => false,
        },
        None => false,
    }
}

/// Whether a text is an IPv4 address.
fn is_ipv4(text: &str) -> bool {
    text.parse::<Ipv4Addr>().is_ok()
}

/// The IPv6 address that an IPv4 one is, as a text.
// unproved(library): std's parser and writer of addresses.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some ==> ipv4_text(text@),
)]
fn mapped_of(text: &str) -> Option<String> {
    let address: Ipv4Addr = text.parse().ok()?;
    Some(address.to_ipv6_mapped().to_string())
}

/// The order of two addresses: the engine orders an IPv4 address as the IPv6
/// one it maps to.
// unproved(pending #5242)
fn addresses(operator: Compare, left: Val, right: Val) -> Predicate {
    let (when, then) = if is_ipv4_constant(&right) {
        let before = if matches!(operator, Compare::Lt | Compare::Le) {
            Truth::True
        } else {
            Truth::False
        };
        (below_ipv6(&left), Term::bool(Predicate::literal(before)))
    } else {
        let either = Predicate::some_of(vec![below_ipv6(&left), below_ipv6(&right)]);
        (either, Term::bool(boxed_order(operator, &left, &right)))
    };
    let plain = Term::bool(test(left, op_of(operator), vec![right]));
    Predicate::truth(Term::choose(vec![(when, then)], Some(plain)))
}

/// The order of a field nobody gave the type of and a text that is a date
/// (`time`) or an address. Where the value is neither, the texts are ordered,
/// or, with `why`, the mapping may order them otherwise.
// unproved(pending #5242)
fn date_or_address(
    left: Val,
    operator: Compare,
    right: Val,
    time: bool,
    why: Option<Unknown>,
) -> Predicate {
    let (word, ty) = if time {
        ("time", Ty::Time)
    } else {
        ("ip", Ty::Ip)
    };
    let kind = Term::call("type_of", vec![left.term.again()]);
    let is = Predicate::test(kind, Op::Eq(None), vec![Term::text(word)], Truth::False);
    let typed = converted(&right, ty);
    let typed = if time {
        test(left.again(), op_of(operator), vec![typed])
    } else {
        addresses(operator, left.again(), typed)
    };
    let typed = Term::bool(typed);
    let boxed = why.map(|why| (why, boxed_order(operator, &left, &right)));
    let plain = test(left, op_of(operator), vec![right]);
    let plain = match boxed {
        Some((why, boxed)) => Predicate::open(&why, plain, boxed),
        None => plain,
    };
    Predicate::truth(Term::choose(vec![(is, typed)], Some(Term::bool(plain))))
}

/// A test that is unknown on a missing value and on a list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        exists|first: Predicate|
            #[trigger] tests_these(
                r,
                first,
                of.term,
                op,
                terms_of(values@),
                single_test(of, values@),
            ),
        forall|m: means::Op, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, vs))]
            usual_op(op, m) && held(w, at, of, v) && held_each(w, at, values@, vs)
                ==> stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, vs)),
)]
pub(super) fn test(of: Val, op: Op, values: Vec<Val>) -> Predicate {
    let single = !of.one || may_be_a_list(&values);
    proof_decl! { let ghost given = values@; let ghost tested = of; let ghost asked_for = op; }
    let values = terms(values);
    proof_decl! { let ghost written = values@; }
    let first = Predicate::test(of.term, op, values, Truth::Unknown);
    proof_decl! { let ghost made = first; }
    let r = if single {
        first.elements(Elements::Single)
    } else {
        first
    };
    proof! {
        assert(written =~= terms_of(given));
        assert(tests_these(r, made, tested.term, asked_for, written, single));
        assert(single == single_test(tested, given));
        assert(tests_these(r, made, tested.term, asked_for, terms_of(given), single_test(tested, given)));
        assert forall|m: means::Op, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, vs))]
            usual_op(asked_for, m) && held(w, at, tested, v) && held_each(w, at, given, vs) implies stays_truth(
                w,
                r,
                at,
                compared_any(w.env, w.module.tokenizers, m, v, vs),
            ) by {
            assert forall|i: int| 0 <= i < written.len() implies stays_worth(
                w,
                #[trigger] written[i],
                at,
                vs[i],
            ) by {
                assert(held(w, at, given[i], vs[i]));
            }
            if !single {
                assert forall|i: int| 0 <= i < vs.len() implies !(one(#[trigger] vs[i]) is List) by {
                    assert(held(w, at, given[i], vs[i]));
                    assert(given[i].one);
                }
            }
            lemma_tests_say(w, r, made, tested.term, asked_for, m, written, single, at, v, vs);
        }
    }
    r
}

/// Whether one of some values may be a list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values@.len() && !(#[trigger] values@[i]).one,
)]
fn may_be_a_list(values: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] values@[j]).one,
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if !values[i].one {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of some values is a vector.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values@.len() && (#[trigger] values@[i]).ty is Vector,
)]
fn has_vector(values: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] values@[j]).ty is Vector),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if matches!(values[i].ty, Ty::Vector) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of some values is a date with more than milliseconds.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values@.len() && is_finer(#[trigger] values@[i]),
)]
fn has_finer(values: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> !is_finer(#[trigger] values@[j]),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if finer(&values[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a value is one of some others.
#[expect(clippy::too_many_lines, reason = "much of it is the proof")]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, of, values@, v, vs))]
            asked(q, w) && held(w, at, of, v) && held_each(w, at, values@, vs) && equal_premise(
                q,
                of,
                values@,
                v,
                vs,
            ) ==> stays_truth(w, r, at, equal_truth(q, of, values@, v, vs)),
)]
pub(super) fn equal(of: Val, values: Vec<Val>) -> Predicate {
    proof_decl! { let ghost given = of; let ghost others = values@; }
    // A vector is compared whole, where a list of anything else has no answer,
    // and the engine says how a finer date stands to a type that only the
    // mapping says.
    let vector = !values.is_empty() && (matches!(of.ty, Ty::Vector) || has_vector(&values));
    let asks_engine = vector || matches!(of.ty, Ty::Unknown) && has_finer(&values);
    if asks_engine {
        return equal_asked(of, &values);
    }
    let ty = if of.text().is_some() && !values.is_empty() {
        values[0].ty
    } else {
        of.ty
    };
    let of = converted(&of, ty);
    proof_decl! { let ghost beside = of; }
    let mut each = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= others.len(),
            values@ == others,
            forall|w: World, at: Scope, vs: Seq<Value>|
                #![trigger held_each(w, at, others, vs)]
                held_each(w, at, others, vs) && texts_read(ty, others, vs) ==> held_each(
                    w,
                    at,
                    each@,
                    all_tested_as(ty, others, vs, i as nat),
                ),
        decreases others.len() - i,
    ))]
    while i < values.len() {
        let value = &values[i];
        proof_decl! { let ghost before = each@; }
        if matches!(ty, Ty::Unknown) && value.text().is_some() {
            let read = readings(value);
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= read@.len(),
                    each@.len() == before.len() + n,
                    forall|j: int| 0 <= j < before.len() ==> #[trigger] each@[j] == before[j],
                    forall|k: int|
                        0 <= k < n ==> (#[trigger] each@[before.len() + k]).term.formal()
                            == read@[k].formal() && each@[before.len() + k].one,
                decreases read@.len() - n,
            ))]
            while n < read.len() {
                each.push(Val::one(read[n].again(), Ty::Text));
                n += 1;
            }
            proof! {
                assert forall|w: World, at: Scope, vs: Seq<Value>|
                    #![trigger held_each(w, at, others, vs)]
                    held_each(w, at, others, vs) && texts_read(ty, others, vs) implies held_each(
                        w,
                        at,
                        each@,
                        all_tested_as(ty, others, vs, (i + 1) as nat),
                    ) by {
                    assert(held(w, at, others[i as int], vs[i as int]));
                    lemma_held_read(w, at, others[i as int], vs, i as int, ty, read@, before, each@, all_tested_as(ty, others, vs, i as nat));
                }
            }
        } else {
            let read = converted(value, ty);
            proof_decl! { let ghost made = read; }
            each.push(read);
            proof! {
                assert forall|w: World, at: Scope, vs: Seq<Value>|
                    #![trigger held_each(w, at, others, vs)]
                    held_each(w, at, others, vs) && texts_read(ty, others, vs) implies held_each(
                        w,
                        at,
                        each@,
                        all_tested_as(ty, others, vs, (i + 1) as nat),
                    ) by {
                    assert(held(w, at, others[i as int], vs[i as int]));
                    lemma_held_one(w, at, others[i as int], vs, i as int, ty, made, before, each@, all_tested_as(ty, others, vs, i as nat));
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost tested = each@; }
    let r = test(of, Op::Eq(None), each);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, given, others, v, vs))]
            asked(q, w) && held(w, at, given, v) && held_each(w, at, others, vs) && equal_premise(
                q,
                given,
                others,
                v,
                vs,
            ) implies stays_truth(w, r, at, equal_truth(q, given, others, v, vs)) by {
            lemma_outright(given, others, v, vs);
            lemma_read_beside(given, others, v, vs, ty);
            lemma_same_held(w, at, given, beside, v);
            let xs = all_tested_as(ty, others, vs, others.len());
            assert(held_each(w, at, tested, xs));
            lemma_all_pairs(q, w, given, v, ty, others, vs, others.len());
            assert(stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, xs)));
        }
    }
    r
}

/// The box that asks the engine how a value and some others compare.
#[verus_verify]
#[verus_spec(r =>
    requires
        values@.len() > 0 && (of.ty is Vector || exists|i: int|
            0 <= i < values@.len() && (#[trigger] values@[i]).ty is Vector) || of.ty is Unknown
            && exists|i: int| 0 <= i < values@.len() && is_finer(#[trigger] values@[i]),
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, of, values@, v, vs))]
            asked(q, w) && held(w, at, of, v) && held_each(w, at, values@, vs) && equal_premise(
                q,
                of,
                values@,
                v,
                vs,
            ) ==> stays_truth(w, r, at, equal_truth(q, of, values@, v, vs)),
)]
fn equal_asked(of: Val, values: &[Val]) -> Predicate {
    proof_decl! { let ghost given = of; }
    let mut args = vec![of.term];
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            args@.len() == i + 1,
            args@[0].formal() == given.term.formal(),
            forall|j: int| 0 <= j < i ==> #[trigger] args@[j + 1].formal() == values@[j].term.formal(),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        args.push(values[i].term.again());
        i += 1;
    }
    proof_decl! { let ghost written = args@; }
    let boxed = pure("==", args);
    proof_decl! { let ghost call_of = boxed; }
    // A test of what the box gives, so that `!=` can negate it.
    let same = Term::boxed(boxed);
    let yes = Term::constant(Constant::Bool(true));
    proof_decl! { let ghost asked_of = same; let ghost truth = yes; }
    let yes = vec![yes];
    proof! { assert(yes@ =~= seq![truth]); }
    let r = Predicate::test(same, Op::Eq(None), yes, Truth::Unknown);
    proof! {
        reveal_strlit("==");
        assert forall|x: means::Term| #[trigger] says_term(asked_of.formal(), x) implies asks(
            x,
            "=="@,
            written,
        ) by {
            lemma_box_asks(call_of, x, written);
        }
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, given, values@, v, vs))]
            asked(q, w) && held(w, at, given, v) && held_each(w, at, values@, vs) && equal_premise(
                q,
                given,
                values@,
                v,
                vs,
            ) implies stays_truth(w, r, at, equal_truth(q, given, values@, v, vs)) by {
            lemma_outright(given, values@, v, vs);
            lemma_equal_boxed(q, w, r, asked_of, truth, written, given, values@, at, v, vs);
        }
    }
    r
}

/// A text the query writes, as the type of what it stands beside.
#[verus_verify]
#[verus_spec(r =>
    ensures
        gives_converted(*of, to, r),
)]
pub(super) fn converted(of: &Val, to: Ty) -> Val {
    if matches!(to, Ty::Time) && is_unread_date(of) {
        // A date in a form that is not read here.
        let of = pure("TO_DATETIME", vec![of.term.again()]);
        return Val::one(Term::boxed(of), Ty::Time);
    }
    let read = match of.text() {
        Some(says) => typed(says, to),
        None => None,
    };
    proof_decl! { let ghost given = read; }
    match read {
        Some(read) => {
            let r = Val::one(Term::constant(read), to);
            proof! {
                let read = given->0;
                let text = text_of(*of)->0;
                assert forall|w: World, at: Scope, v: Value|
                    #![trigger stays_worth(w, of.term, at, v), meaning::converted(to, v)]
                    stays_worth(w, of.term, at, v) && v == Value::Str(text) && (to is Time
                        ==> meaning::dated(text) is Some && read_as_meant(text)) && (to is Ip
                        ==> meaning::addressed(text) is Some && read_as_meant(text)) implies stays_worth(
                    w,
                    r.term,
                    at,
                    meaning::converted(to, v),
                ) by {
                    match read {
                        Constant::Ip(own) => lemma_ip_worth(w, own, r.term, at),
                        _ => lemma_read_constant(w, read, r.term, at),
                    }
                }
            }
            r
        }
        None => {
            let r = of.again();
            proof! {
                assert forall|w: World, at: Scope, v: Value|
                    #![trigger stays_worth(w, of.term, at, v), meaning::converted(to, v)]
                    stays_worth(w, of.term, at, v) && (match text_of(*of) {
                        Some(text) => v == Value::Str(text) && (to is Time ==> meaning::dated(text)
                            is Some && read_as_meant(text)) && (to is Ip
                            ==> meaning::addressed(text) is Some && read_as_meant(text)),
                        None => !(v is Str),
                    }) implies stays_worth(w, r.term, at, meaning::converted(to, v)) by {
                    lemma_same_worth(w, of.term, r.term, at, v);
                }
            }
            r
        }
    }
}

/// Whether a value is a text that is no date [`instant`] reads.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (text_of(*of) matches Some(says) && instant_in(says) is None),
)]
fn is_unread_date(of: &Val) -> bool {
    match of.text() {
        Some(says) => instant(says).is_none(),
        None => false,
    }
}

/// The constant of a type that a text stands for.
#[verus_verify]
#[verus_spec(r =>
    ensures
        match to {
            Ty::Time => match instant_in(says@) {
                Some(at) => r matches Some(Constant::Time(n)) && (i64::MIN <= meaning::millis(at)
                    ==> n == meaning::millis(at)),
                None => r is None,
            },
            Ty::Bool => r == Some(Constant::Bool(fold(Case::Ascii, says@) == "true"@)),
            Ty::Ip => match address_of(says@) {
                Some(own) => r matches Some(Constant::Ip(a)) && a@ == own,
                None => r is None,
            },
            _ => r is None,
        },
)]
fn typed(says: &str, to: Ty) -> Option<Constant> {
    match to {
        Ty::Time => Some(Constant::Time(to_milliseconds(instant(says)?))),
        Ty::Bool => Some(Constant::Bool(says_true(says))),
        Ty::Ip => Some(Constant::Ip(address(says)?)),
        _ => None,
    }
}

/// An instant as a `date` holds it: it has milliseconds, and the engine drops
/// what is past them.
#[verus_verify]
#[verus_spec(r =>
    ensures
        i64::MIN <= meaning::millis(at as int) ==> r == meaning::millis(at as int),
)]
fn to_milliseconds(at: i64) -> i64 {
    match at.checked_rem_euclid(1_000_000) {
        Some(rest) => at.checked_sub(rest).unwrap_or(i64::MIN),
        None => at,
    }
}

/// Whether a text is `true`, in any letter case.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, says@) == "true"@),
)]
fn says_true(says: &str) -> bool {
    lowered(says).as_str() == "true"
}

/// The boolean a text writes where people write it for one, in any letter case:
/// `true`, `false`, `yes`, `no`, `on` and `off`. Beside a boolean the engine reads
/// every text but `true` as `false` (`stringToBoolean`); beside a column of no
/// known type only these get that reading, so that a usual comparison of texts
/// stays as it is written.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == if fold(Case::Ascii, says@) == "true"@ {
            Some(true)
        } else if boolean_word(fold(Case::Ascii, says@)) {
            Some(false)
        } else {
            None::<bool>
        },
)]
pub(super) fn boolean_written(says: &str) -> Option<bool> {
    let small = lowered(says);
    let small = small.as_str();
    if small == "true" {
        Some(true)
    } else if small == "false" || small == "yes" || small == "no" || small == "on" || small == "off"
    {
        Some(false)
    } else {
        None
    }
}

/// Every value a text may stand for beside a field whose type nobody gave.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, s: Text|
            #![trigger stays_worth(w, of.term, at, Value::Str(s))]
            text_of(*of) == Some(s) && stays_worth(w, of.term, at, Value::Str(s))
                && plainly(of.term.formal()) && read_as_meant(s) ==> r@.len() == readings_of(s).len()
                && forall|k: int|
                0 <= k < r@.len() ==> plainly((#[trigger] r@[k]).formal()) && stays_worth(
                    w,
                    r@[k],
                    at,
                    readings_of(s)[k],
                ),
)]
pub(super) fn readings(of: &Val) -> Vec<Term> {
    let mut out = vec![of.term.again()];
    proof_decl! {
        let ghost first = out@[0];
        let ghost mut time: Seq<Term> = Seq::empty();
        let ghost mut moment: i64 = 0;
        let ghost mut ip: Seq<Term> = Seq::empty();
        let ghost mut own: String = arbitrary();
        let ghost mut truth: Seq<Term> = Seq::empty();
    }
    if let Some(says) = of.text() {
        if let Some(at) = instant(says) {
            let read = Term::constant(Constant::Time(at));
            proof! {
                time = seq![read];
                moment = at;
            }
            out.push(read);
        }
        if let Some(at) = address(says) {
            proof! { own = at; }
            let read = Term::constant(Constant::Ip(at));
            proof! { ip = seq![read]; }
            out.push(read);
        }
        if let Some(of) = boolean_written(says) {
            let read = Term::constant(Constant::Bool(of));
            proof! { truth = seq![read]; }
            out.push(read);
        }
        proof! {
            reveal_strlit("true");
            reveal_strlit("false");
            assert(out@ =~= seq![first] + time + ip + truth);
            assert forall|w: World, at: Scope, s: Text|
                #![trigger stays_worth(w, of.term, at, Value::Str(s))]
                text_of(*of) == Some(s) && stays_worth(w, of.term, at, Value::Str(s)) && plainly(
                    of.term.formal(),
                ) && read_as_meant(s) implies out@.len() == readings_of(s).len() && forall|k: int|
                0 <= k < out@.len() ==> plainly((#[trigger] out@[k]).formal()) && stays_worth(
                    w,
                    out@[k],
                    at,
                    readings_of(s)[k],
                ) by {
                lemma_readings_worth(w, of.term, at, s, first, time, moment, ip, own, truth);
            }
        }
    }
    out
}

/// Whether a text is a date with more than milliseconds, which a `date` and a
/// `date_nanos` read as two.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == is_finer(*of),
)]
fn finer(of: &Val) -> bool {
    let Some(says) = of.text() else { return false };
    match instant(says) {
        Some(at) => match at.checked_rem_euclid(1_000_000) {
            Some(rest) => rest != 0,
            None => false,
        },
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::mapped_of;

    #[test]
    fn an_ipv4_text_is_also_the_ipv6_address_it_maps_to() {
        assert_eq!(
            mapped_of("10.9.9.9").as_deref(),
            Some("::ffff:10.9.9.9"),
            "the address"
        );
        for text in [
            "::1",
            "::ffff:10.9.9.9",
            "10.9.9",
            "010.0.0.1",
            "10.0.0.0/8",
            "a",
            "",
        ] {
            assert_eq!(mapped_of(text), None, "{text:?}");
        }
    }
}
