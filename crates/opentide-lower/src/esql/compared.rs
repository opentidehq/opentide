//! Comparisons: which of two comes first, and whether a value is one of some
//! others, each read as the types of both say.
//!
//! Verus: proved in #5242

use std::net::Ipv4Addr;

use opentide_esql::reading::{Compare, Expr};

#[cfg(verus_keep_ghost)]
use super::among_proof::one_casing;
#[cfg(verus_keep_ghost)]
use super::compared_proof::{
    agrees_pair, all_tested_as, asked, boolean_word, compared_any, equal_premise, equal_truth,
    held, held_each, is_finer, lemma_all_pairs, lemma_box_asks, lemma_equal_boxed, lemma_held_one,
    lemma_held_read, lemma_ip_worth, lemma_mapped_dropped, lemma_ordered_boxed, lemma_outright,
    lemma_read_beside, lemma_read_constant, lemma_readings_worth, lemma_same_held,
    lemma_same_worth, lemma_tests_say, ordered_box, outright, readings_of, single_test, terms_of,
    tests_these, texts_read, usual_op,
};
#[cfg(verus_keep_ghost)]
use super::compared_said::{
    also_mapped, equal_made, finished, ipv4_text, lemma_reads_proved, lemma_sides_proved,
    lemma_truth_equal, mapped_address, maps_to,
};
use super::condition::{negated_if, turned};
use super::expr::{Lower, Stands, pure, terms};
#[cfg(verus_keep_ghost)]
use super::fits::{compare_of, gives_converted, keeps, proved, read_as_meant, text_of, truth_of};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::ordered_proof::{
    apart_made, by_mapping_made, chosen_made, in_text, is_a, lemma_addresses, lemma_any_order,
    lemma_apart, lemma_beside_address, lemma_beside_no_address, lemma_beside_no_time,
    lemma_beside_time, lemma_by_mapping, lemma_chosen, lemma_is_a, lemma_is_in,
    lemma_orders_beside, lemma_orders_boxed, lemma_orders_finer, lemma_orders_mapped,
    lemma_orders_typed, lemma_truth_order, order_made, order_said, orders, orders_addresses,
    tested_not, tested_order, where_made,
};
use super::same::lowered;
#[cfg(verus_keep_ghost)]
use super::value::address_of;
use super::value::{Ty, Val, address, version_ordered};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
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
    /// after it, which turns an order round.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            compare_of(*expr, operator, *left, *right) && proved(*expr)
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
            // Of a casing and a text, whatever it stands beside is not asked.
            compare_of(*expr, operator, *left, *right) && one_casing(*expr) && !stands.several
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
            {
                lemma_sides_proved(*expr, operator, *left, *right);
                if operator is Eq || operator is Ne {
                    lemma_truth_equal(
                        before, cased, after_left, r, *expr, operator, *left, *right, given_left,
                        given_right, stands, whole,
                    );
                } else {
                    let swap = choose|swap: bool| order_made(given_left, given_right, operator, r, swap);
                    lemma_truth_order(
                        before, cased, after_left, r, *expr, operator, *left, *right, given_left,
                        given_right, stands, whole, swap,
                    );
                }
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
            operator is Eq || operator is Ne ==> finished(a, b, operator, r),
            !(operator is Eq || operator is Ne) ==> exists|swap: bool|
                order_made(a, b, operator, r, swap),
    )]
    fn sides(&self, a: Val, b: Val, operator: Compare) -> Predicate {
        // No constant has a type that only the mapping says.
        let swap = (a.literal() && !b.literal() && !matches!(a.ty, Ty::Unknown))
            || (a.text().is_some() && b.text().is_none());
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
                proof_decl! {
                    let ghost also = mapped is Some;
                    let ghost mapped_text = mapped;
                }
                let mut values = vec![second];
                if let Some(mapped) = mapped {
                    values.push(Val::one(Term::constant(Constant::Ip(mapped)), Ty::Ip));
                }
                proof_decl! { let ghost listed = values@; }
                let equal_to = equal(first, values);
                proof_decl! { let ghost made = equal_to; }
                let r = negated_if(matches!(operator_after, Compare::Ne), equal_to);
                proof! {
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
                    if also {
                        let more = listed[1];
                        let own = mapped_text->0;
                        let a = meaning::addressed(own@)->0;
                        assert forall|w: World, at: Scope| #[trigger] held(w, at, more, a) by {
                            lemma_ip_worth(w, own, more.term, at);
                        }
                        assert(maps_to(more, a));
                        assert(listed.take(1) =~= seq![sv]);
                        assert(also_mapped(fv, listed) == (text_of(fv) is None && text_of(sv) is Some
                            && !meaning::finer(text_of(sv)->0) && (fv.ty is Ip || fv.ty is Unknown)));
                    } else {
                        assert(listed =~= seq![sv]);
                    }
                    assert(equal_made(given_left, given_right, operator, r, made, swap, fv, sv));
                }
                r
            }
            _ => {
                let r = self.ordered(first, operator_after, second);
                proof! {
                    reveal(order_made);
                    assert(order_made(given_left, given_right, operator, r, swap));
                }
                r
            }
        }
    }

    /// Which of two comes first. A text of the query is on the right, or both
    /// sides are one.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            !(operator is Eq || operator is Ne) && (text_of(left) is Some ==> text_of(right) is Some)
                ==> orders(r, left, operator, right),
    )]
    fn ordered(&self, left: Val, operator: Compare, right: Val) -> Predicate {
        proof_decl! { let ghost given_left = left; let ghost given_right = right; }
        // Elasticsearch orders no vectors.
        if matches!(left.ty, Ty::Version | Ty::Vector)
            || matches!(right.ty, Ty::Version | Ty::Vector)
        {
            let r = boxed_order(operator, &left, &right);
            proof! { lemma_orders_boxed(r, left, operator, right); }
            return r;
        }
        if !matches!(left.ty, Ty::Unknown) {
            let four = match right.text() {
                Some(says) => is_ipv4(says),
                None => false,
            };
            let right = converted(&right, left.ty);
            proof_decl! { let ghost read = right; }
            let by_address = matches!(left.ty, Ty::Ip) || matches!(right.ty, Ty::Ip);
            let r = if by_address {
                addresses(operator, &left, &right, four)
            } else {
                tests(&left, operator, &right)
            };
            proof! {
                lemma_orders_typed(r, given_left, operator, given_right, read, four, by_address);
            }
            return r;
        }
        let Some(says) = right.text() else {
            if matches!(right.ty, Ty::Ip) {
                let r = addresses(operator, &left, &right, false);
                proof! { lemma_orders_beside(r, given_left, operator, given_right, true); }
                return r;
            }
            if !matches!(right.ty, Ty::Unknown) {
                let r = tests(&left, operator, &right);
                proof! { lemma_orders_beside(r, given_left, operator, given_right, false); }
                return r;
            }
            // Two addresses, or two versions, have an order of their own.
            let r = self.by_mapping(&left, operator, &right);
            proof! { lemma_orders_mapped(r, given_left, operator, given_right); }
            return r;
        };
        // The text is a date or an address where the field is one.
        if finer(&right) {
            let r = boxed_order(operator, &left, &right);
            proof! { lemma_orders_finer(r, left, operator, right); }
            return r;
        }
        let as_time = instant(says).is_some();
        let as_address = address(says).is_some();
        let four = is_ipv4(says);
        let mapped = version_ordered(says);
        let mut r = if mapped {
            self.by_mapping(&left, operator, &right)
        } else {
            tests(&left, operator, &right)
        };
        proof_decl! { let ghost plain = r; }
        proof! {
            if !as_time {
                lemma_beside_no_time(plain, given_left, operator, given_right, mapped);
            }
        }
        if as_time {
            let read = converted(&right, Ty::Time);
            proof_decl! { let ghost as_read = read; }
            let typed = tests(&left, operator, &read);
            proof_decl! { let ghost of_time = typed; }
            r = where_a(&left, "time", typed, r);
            proof! {
                lemma_beside_time(r, plain, of_time, given_left, operator, given_right, as_read, mapped);
            }
        }
        proof_decl! { let ghost dated = r; }
        proof! {
            if !as_address {
                lemma_beside_no_address(dated, given_left, operator, given_right);
            }
        }
        if as_address {
            let read = converted(&right, Ty::Ip);
            proof_decl! { let ghost as_read = read; }
            let typed = addresses(operator, &left, &read, four);
            proof_decl! { let ghost of_ip = typed; }
            r = where_a(&left, "ip", typed, r);
            proof! {
                lemma_beside_address(r, dated, of_ip, given_left, operator, given_right, as_read, four);
            }
        }
        r
    }

    /// The order of two of which only the mapping says how they compare: by
    /// their characters and numbers, or as the engine says.
    #[verus_spec(r =>
        ensures
            !(operator is Eq || operator is Ne) ==> by_mapping_made(r, *left, operator, *right),
    )]
    fn by_mapping(&self, left: &Val, operator: Compare, right: &Val) -> Predicate {
        let why = self.unknown("mapping", left.column());
        let boxed = boxed_order(operator, left, right);
        let plain = tests(left, operator, right);
        proof_decl! { let ghost asked_for = boxed; let ghost tested = plain; }
        let r = Predicate::open(&why, plain, boxed);
        proof! {
            if !(operator is Eq || operator is Ne) {
                lemma_by_mapping(r, why, tested, asked_for, *left, operator, *right);
            }
        }
        r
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

/// The test of an order.
#[verus_spec(r =>
    ensures
        !(operator is Eq || operator is Ne) ==> tested_order(r, *left, operator, *right),
)]
fn tests(left: &Val, operator: Compare, right: &Val) -> Predicate {
    let (one, other) = (left.again(), right.again());
    proof_decl! { let ghost a = one; let ghost b = other; }
    let values = vec![other];
    proof_decl! { let ghost listed = values@; }
    let r = test(one, op_of(operator), values);
    proof! {
        assert(listed =~= seq![b]);
        if !(operator is Eq || operator is Ne) {
            let m = meaning::test_op(operator);
            assert forall|w: World, at: Scope, v: Value, u: Value|
                #![trigger held(w, at, *left, v), held(w, at, *right, u)]
                held(w, at, *left, v) && held(w, at, *right, u) implies stays_truth(
                w, r, at, order_said(w, operator, v, u)) by {
                lemma_same_held(w, at, *left, a, v);
                lemma_same_held(w, at, *right, b, u);
                assert(held_each(w, at, listed, seq![u]));
                assert(stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, seq![u])));
                lemma_any_order(w, operator, v, u);
            }
        }
    }
    r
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

/// Whether a value is an address of a network that the query does not write.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, in_text(w, v, network@))]
            held(w, at, *of, v) ==> stays_truth(w, r, at, in_text(w, v, network@)),
)]
pub(super) fn is_in(of: &Val, network: &str) -> Predicate {
    let written = Val::one(Term::text(network), Ty::Text);
    proof_decl! { let ghost term = written; }
    let values = vec![written];
    let again = of.again();
    proof_decl! { let ghost listed = values@; let ghost tested = again; }
    let r = test(again, Op::Cidr, values);
    proof! {
        assert(listed =~= seq![term]);
        lemma_is_in(r, *of, tested, term, listed, network@);
    }
    r
}

/// Whether a text is an IPv4 address.
// unproved(library): std's reader of addresses.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r ==> (meaning::addressed(text@) matches Some(v) && v matches Value::Ip(false, _)),
)]
fn is_ipv4(text: &str) -> bool {
    text.parse::<Ipv4Addr>().is_ok()
}

/// The IPv6 address that an IPv4 one is, as a text.
// unproved(library): std's parser and writer of addresses.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(own) ==> ipv4_text(text@) && (meaning::addressed(own@) matches Some(a)
            && mapped_address(a)),
)]
fn mapped_of(text: &str) -> Option<String> {
    let address: Ipv4Addr = text.parse().ok()?;
    Some(address.to_ipv6_mapped().to_string())
}

/// The order of two addresses: the engine orders an IPv4 address as the IPv6
/// one it maps to, where a module has every IPv4 address first. So one below
/// `::ffff:0.0.0.0` beside an IPv4 one is in the other order. With `four` the
/// right one is an IPv4 address.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        !(operator is Eq || operator is Ne) ==> orders_addresses(r, *left, operator, *right, four),
)]
fn addresses(operator: Compare, left: &Val, right: &Val, four: bool) -> Predicate {
    let low = is_in(left, "::/80");
    proof_decl! { let ghost left_low = low; }
    let apart = if four {
        low
    } else {
        let one = vec![low, is_in(right, "0.0.0.0/0")];
        proof_decl! { let ghost first = one@; }
        let one = Predicate::all(one);
        let other = vec![is_in(left, "0.0.0.0/0"), is_in(right, "::/80")];
        proof_decl! { let ghost second = other@; }
        let other = Predicate::all(other);
        let either = vec![one, other];
        proof_decl! { let ghost both = either@; }
        let r = Predicate::some_of(either);
        proof! { lemma_apart(r, both, first, second, *left, *right); }
        r
    };
    proof_decl! { let ghost asked_for = apart; }
    let plain = tests(left, operator, right);
    proof_decl! { let ghost tested = plain; }
    let turned_round = negated_if(true, tests(left, operator, right));
    proof_decl! { let ghost reversed = turned_round; }
    proof! {
        if !(operator is Eq || operator is Ne) {
            assert(tested_not(reversed, *left, operator, *right));
        }
        if four {
            assert(apart_made(asked_for, *left, *right, true));
        }
    }
    let r = chosen(apart, turned_round, plain);
    proof! {
        if !(operator is Eq || operator is Ne) {
            lemma_addresses(
                r, asked_for, reversed, tested, *left, operator, *right, four,
            );
        }
    }
    r
}

/// `then` where a value is of this type, by the module's name of it, and `other`
/// where it is of none.
#[verus_spec(r =>
    ensures
        where_made(r, *of, name@, then, other),
)]
fn where_a(of: &Val, name: &str, then: Predicate, other: Predicate) -> Predicate {
    let args = vec![of.term.again()];
    proof_decl! { let ghost written = args@; let ghost thens = then; let ghost others = other; }
    let kind = Term::call("type_of", args);
    proof_decl! { let ghost called = kind; }
    let kind = Val::one(kind, Ty::Text);
    proof_decl! { let ghost asked_of = kind; }
    let values = vec![Val::one(Term::text(name), Ty::Text)];
    proof_decl! { let ghost listed = values@; }
    let is = test(kind, Op::Eq(None), values);
    proof_decl! { let ghost when = is; }
    let r = chosen(is, then, other);
    proof! {
        assert forall|w: World, at: Scope, v: Value, t: opentide_semantics::truth::Truth|
            #![trigger held(w, at, *of, v), stays_truth(w, thens, at, t)]
            held(w, at, *of, v) && is_a(v, name@) && stays_truth(w, thens, at, t)
                implies stays_truth(w, r, at, t) by {
            let c = lemma_is_a(w, when, called, asked_of, listed, written, *of, at, v, name@);
            assert(stays_truth(w, when, at, c));
        }
        assert forall|w: World, at: Scope, v: Value, t: opentide_semantics::truth::Truth|
            #![trigger held(w, at, *of, v), stays_truth(w, others, at, t)]
            held(w, at, *of, v) && !is_a(v, name@) && stays_truth(w, others, at, t)
                implies stays_truth(w, r, at, t) by {
            let c = lemma_is_a(w, when, called, asked_of, listed, written, *of, at, v, name@);
            assert(stays_truth(w, when, at, c));
        }
    }
    r
}

/// One predicate where another is true, and a third where it is not.
#[verus_spec(r =>
    ensures
        chosen_made(r, is, then, other),
)]
fn chosen(is: Predicate, then: Predicate, other: Predicate) -> Predicate {
    proof_decl! { let ghost given = is; let ghost first = then; let ghost second = other; }
    let then = Term::bool(then);
    let other = Term::bool(other);
    proof_decl! { let ghost a = then; let ghost b = other; }
    let cases = vec![(is, then)];
    proof_decl! { let ghost listed = cases@; }
    let term = Term::choose(cases, Some(other));
    proof_decl! { let ghost made = term; }
    let r = Predicate::truth(term);
    proof! {
        assert(listed =~= seq![(given, a)]);
        lemma_chosen(r, made, listed, given, a, b, first, second);
    }
    r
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
        // Of an address and the IPv6 one that it maps to, as of the first alone: a value is
        // held in one form, so the test of the other finds nothing.
        also_mapped(of, values@) ==> forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, of, values@.take(1), v, vs))]
            asked(q, w) && held(w, at, of, v) && held_each(w, at, values@.take(1), vs)
                && equal_premise(q, of, values@.take(1), v, vs) ==> stays_truth(
                w,
                r,
                at,
                equal_truth(q, of, values@.take(1), v, vs),
            ),
)]
pub(super) fn equal(of: Val, values: Vec<Val>) -> Predicate {
    proof_decl! { let ghost given = of; let ghost others = values@; }
    // A vector is compared whole, where a list of anything else has no answer,
    // and the engine says how a finer date stands to a type that only the
    // mapping says.
    let vector = !values.is_empty() && (matches!(of.ty, Ty::Vector) || has_vector(&values));
    let asks_engine = vector || matches!(of.ty, Ty::Unknown) && has_finer(&values);
    if asks_engine {
        proof! {
            // Nothing is asked of the engine of an address and its mapped one.
            if also_mapped(of, values@) {
                lemma_mapped_not_asked(of, values@);
            }
        }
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
        assert forall|w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger held(w, at, beside, v), held_each(w, at, others, vs)]
            admits(w.module, w.env) && held(w, at, beside, v) && held_each(w, at, others, vs)
                && texts_read(ty, others, vs) implies stays_truth(
            w,
            r,
            at,
            compared_any(
                w.env,
                w.module.tokenizers,
                means::Op::Eq,
                v,
                all_tested_as(ty, others, vs, others.len()),
            ),
        ) by {
            assert(held_each(w, at, tested, all_tested_as(ty, others, vs, others.len())));
        }
        assert(tests_all(r, beside, others, ty)) by {
            reveal(tests_all);
        }
        lemma_equal_says(r, given, beside, others, ty);
    }
    r
}

// What `equal` tests of an IPv4 text and its mapped address is what it tests of the text
// alone: the values held of the two, and the answer.
#[cfg(verus_keep_ghost)]
verus! {

/// What the test that `equal` writes says, of whatever is held of the value and the
/// others.
#[verifier::opaque]
spec fn tests_all(r: Predicate, beside: Val, others: Seq<Val>, ty: Ty) -> bool {
    forall|w: World, at: Scope, v: Value, vs: Seq<Value>|
        #![trigger held(w, at, beside, v), held_each(w, at, others, vs)]
        admits(w.module, w.env) && held(w, at, beside, v) && held_each(w, at, others, vs)
            && texts_read(ty, others, vs) ==> stays_truth(
            w,
            r,
            at,
            compared_any(
                w.env,
                w.module.tokenizers,
                means::Op::Eq,
                v,
                all_tested_as(ty, others, vs, others.len()),
            ),
        )
}

/// Nothing is asked of the engine of an address and its mapped one: no run that the
/// theorem is of comes to the box.
proof fn lemma_mapped_not_asked(given: Val, others: Seq<Val>)
    requires
        also_mapped(given, others),
    ensures
        forall|q: Asked, v: Value, vs: Seq<Value>|
            vs.len() == 1 && #[trigger] equal_premise(q, given, others.take(1), v, vs) ==> !(
            others.len() > 0 && (given.ty is Vector || exists|i: int|
                0 <= i < others.len() && (#[trigger] others[i]).ty is Vector)) && !(
            given.ty is Unknown && exists|i: int|
                0 <= i < others.len() && is_finer(#[trigger] others[i])),
{
    assert forall|q: Asked, v: Value, vs: Seq<Value>|
        vs.len() == 1 && #[trigger] equal_premise(q, given, others.take(1), v, vs) implies !(
    others.len() > 0 && (given.ty is Vector || exists|i: int|
        0 <= i < others.len() && (#[trigger] others[i]).ty is Vector)) && !(given.ty is Unknown
        && exists|i: int| 0 <= i < others.len() && is_finer(#[trigger] others[i])) by {
        let one = others.take(1);
        assert(one[0] == others[0]);
        lemma_outright(given, one, v, vs);
        assert(!outright(given, one));
        assert forall|i: int| 0 <= i < others.len() implies !is_finer(#[trigger] others[i]) && !(
        others[i].ty is Vector) by {
            if i == 0 {
                assert(one[0] == others[i]);
            }
        }
    }
}

/// The two things that `equal` promises of the test it writes.
#[verifier::spinoff_prover]
proof fn lemma_equal_says(r: Predicate, given: Val, beside: Val, others: Seq<Val>, ty: Ty)
    requires
        tests_all(r, beside, others, ty),
        gives_converted(given, ty, beside),
        ty == if text_of(given) is Some && others.len() > 0 {
            others[0].ty
        } else {
            given.ty
        },
        !(others.len() > 0 && (given.ty is Vector || exists|i: int|
            0 <= i < others.len() && (#[trigger] others[i]).ty is Vector)),
        !(given.ty is Unknown && exists|i: int|
            0 <= i < others.len() && is_finer(#[trigger] others[i])),
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, given, others, v, vs))]
            asked(q, w) && held(w, at, given, v) && held_each(w, at, others, vs) && equal_premise(
                q,
                given,
                others,
                v,
                vs,
            ) ==> stays_truth(w, r, at, equal_truth(q, given, others, v, vs)),
        also_mapped(given, others) ==> forall|
            q: Asked,
            w: World,
            at: Scope,
            v: Value,
            vs: Seq<Value>,
        |
            #![trigger stays_truth(w, r, at, equal_truth(q, given, others.take(1), v, vs))]
            asked(q, w) && held(w, at, given, v) && held_each(w, at, others.take(1), vs)
                && equal_premise(q, given, others.take(1), v, vs) ==> stays_truth(
                w,
                r,
                at,
                equal_truth(q, given, others.take(1), v, vs),
            ),
{
    reveal(tests_all);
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
        lemma_all_pairs(q, w, given, v, ty, others, vs, others.len());
        assert(stays_truth(
            w,
            r,
            at,
            compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, xs),
        ));
    }
    if also_mapped(given, others) {
        let one = others.take(1);
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, equal_truth(q, given, one, v, vs))]
            asked(q, w) && held(w, at, given, v) && held_each(w, at, one, vs) && equal_premise(
                q,
                given,
                one,
                v,
                vs,
            ) implies stays_truth(w, r, at, equal_truth(q, given, one, v, vs)) by {
            let (both, xs) = lemma_mapped_tested(q, w, at, given, others, ty, v, vs);
            lemma_same_held(w, at, given, beside, v);
            let ys = all_tested_as(ty, others, both, others.len());
            assert(stays_truth(
                w,
                r,
                at,
                compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, ys),
            ));
        }
    }
}

proof fn lemma_mapped_tested(
    q: Asked,
    w: World,
    at: Scope,
    given: Val,
    others: Seq<Val>,
    ty: Ty,
    v: Value,
    vs: Seq<Value>,
) -> (r: (Seq<Value>, Seq<Value>))
    requires
        also_mapped(given, others),
        ty == given.ty,
        asked(q, w),
        held_each(w, at, others.take(1), vs),
        equal_premise(q, given, others.take(1), v, vs),
    ensures
        held_each(w, at, others, r.0),
        texts_read(ty, others, r.0),
        compared_any(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            v,
            all_tested_as(ty, others, r.0, 2),
        ) == equal_truth(q, given, others.take(1), v, vs),
{
    let one = others.take(1);
    let a = choose|a: Value| #[trigger] maps_to(others[1], a);
    let both = vs.push(a);
    assert(one[0] == others[0]);
    assert(both[0] == vs[0]);
    lemma_outright(given, one, v, vs);
    lemma_read_beside(given, one, v, vs, ty);
    assert(held(w, at, one[0], vs[0]));
    assert(held(w, at, others[1], a));
    assert forall|i: int| 0 <= i < others.len() implies held(
        w,
        at,
        #[trigger] others[i],
        both[i],
    ) by {
        if i == 1 {
            assert(both[1] == a);
        }
    }
    assert forall|i: int| 0 <= i < others.len() implies (text_of(#[trigger] others[i]) matches Some(
        s,
    ) ==> both[i] == Value::Str(s) && read_as_meant(s) && (ty is Time ==> meaning::dated(s) is Some)
        && (ty is Ip ==> meaning::addressed(s) is Some)) by {
        if i == 0 {
            assert(text_of(one[0]) == text_of(others[0]));
        }
    }
    let xs = all_tested_as(ty, one, vs, 1);
    lemma_all_pairs(q, w, given, v, ty, one, vs, 1);
    assert(all_tested_as(ty, others, both, 2) =~= xs.push(a)) by {
        reveal_with_fuel(all_tested_as, 3);
    }
    assert(agrees_pair(given.ty, text_of(given), v, one[0].ty, text_of(one[0]), vs[0]));
    assert(xs.len() > 0) by {
        reveal_with_fuel(all_tested_as, 2);
    }
    lemma_mapped_dropped(w, v, xs, a);
    (both, xs)
}

} // verus!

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
