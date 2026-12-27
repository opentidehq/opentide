//! Comparisons: which of two comes first, and whether a value is one of some
//! others, each read as the types of both say.
//!
//! Verus: pending #5242

use std::net::Ipv4Addr;

use opentide_esql::reading::{Compare, Expr};
use opentide_mir::Kind as Is;

use super::condition::turned;
use super::expr::{Lower, Stands, constant, pure, terms};
#[cfg(verus_keep_ghost)]
use super::fits::{compare_of, gives_converted, keeps, truth_of};
use super::value::{Ty, Val, address, versioned};
use crate::form::{Constant, Op, Predicate, Term};
use crate::texts::time::instant;
use crate::words::{Elements, Truth};
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `==`, `!=`, `<` and the like. A literal is read as what stands beside it.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            compare_of(*expr, operator, *left, *right) ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    pub(super) fn comparison(
        &mut self,
        expr: &Expr,
        operator: Compare,
        left: &Expr,
        right: &Expr,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        if let Some(as_one) = self.recased(expr, operator, left, right, under_not, stands) {
            return as_one;
        }
        let left = self.value(left, stands);
        let right = self.value(right, stands);
        let (left, right, operator) = if left.literal() && !right.literal() {
            (right, left, turned(operator))
        } else {
            (left, right, operator)
        };
        match operator {
            Compare::Eq => equal(left, vec![right]),
            Compare::Ne => equal(left, vec![right]).negated(),
            Compare::Lt | Compare::Le | Compare::Gt | Compare::Ge => {
                self.ordered(left, operator, right)
            }
        }
    }

    /// Which of two comes first.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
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
            return date_or_address(left, operator, right, time);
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
// unproved(pending #5242)
fn op_of(operator: Compare) -> Op {
    match operator {
        Compare::Lt => Op::Lt,
        Compare::Le => Op::Le,
        Compare::Gt => Op::Gt,
        _ => Op::Ge,
    }
}

/// An order no node says, as a box.
// unproved(pending #5242)
fn boxed_order(operator: Compare, left: &Val, right: &Val) -> Predicate {
    let name = match operator {
        Compare::Lt => "<",
        Compare::Le => "<=",
        Compare::Gt => ">",
        _ => ">=",
    };
    let args = vec![left.term.again(), right.term.again()];
    Predicate::truth(Term::boxed(pure(name, args)))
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
/// (`time`) or an address.
// unproved(pending #5242)
fn date_or_address(left: Val, operator: Compare, right: Val, time: bool) -> Predicate {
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
    let plain = Term::bool(test(left, op_of(operator), vec![right]));
    Predicate::truth(Term::choose(vec![(is, typed)], Some(plain)))
}

/// A test that is unknown on a missing value and on a list.
// unproved(pending #5242)
pub(super) fn test(of: Val, op: Op, values: Vec<Val>) -> Predicate {
    let single = !of.one || may_be_a_list(&values);
    let made = Predicate::test(of.term, op, terms(values), Truth::Unknown);
    if single {
        made.elements(Elements::Single)
    } else {
        made
    }
}

/// Whether one of some values may be a list.
// unproved(pending #5242)
fn may_be_a_list(values: &[Val]) -> bool {
    let mut i = 0;
    while i < values.len() {
        if !values[i].one {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of some values is a vector.
// unproved(pending #5242)
fn has_vector(values: &[Val]) -> bool {
    let mut i = 0;
    while i < values.len() {
        if matches!(values[i].ty, Ty::Vector) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of some values is a date with more than milliseconds.
// unproved(pending #5242)
fn has_finer(values: &[Val]) -> bool {
    let mut i = 0;
    while i < values.len() {
        if finer(&values[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a value is one of some others.
// unproved(pending #5242)
pub(super) fn equal(of: Val, values: Vec<Val>) -> Predicate {
    let ty = if matches!(of.ty, Ty::Text) && of.literal() && !values.is_empty() {
        values[0].ty
    } else {
        of.ty
    };
    let of = converted(&of, ty);
    // A vector is compared whole, where a list of anything else has no answer.
    let vector = matches!(ty, Ty::Vector) || has_vector(&values);
    if vector || (matches!(ty, Ty::Unknown) && has_finer(&values)) {
        let mut args = vec![of.term];
        let mut i = 0;
        while i < values.len() {
            args.push(values[i].term.again());
            i += 1;
        }
        // A test of what the box gives, so that `!=` can negate it.
        let same = Term::boxed(pure("==", args));
        let yes = vec![Term::constant(Constant::Bool(true))];
        return Predicate::test(same, Op::Eq(None), yes, Truth::Unknown);
    }
    let mut each = Vec::new();
    let mut i = 0;
    while i < values.len() {
        let value = &values[i];
        if matches!(ty, Ty::Unknown) && value.text().is_some() {
            let read = readings(value);
            let mut n = 0;
            while n < read.len() {
                each.push(Val::one(read[n].again(), Ty::Text));
                n += 1;
            }
        } else {
            each.push(converted(value, ty));
        }
        i += 1;
    }
    test(of, Op::Eq(None), each)
}

/// A text the query writes, as the type of what it stands beside.
// unproved(pending #5242)
#[verus_verify(external_body)]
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
    match read {
        Some(read) => constant(read, to),
        None => of.again(),
    }
}

/// Whether a value is a text that is no date [`instant`] reads.
// unproved(pending #5242)
fn is_unread_date(of: &Val) -> bool {
    match of.text() {
        Some(says) => instant(says).is_none(),
        None => false,
    }
}

/// The constant of a type that a text stands for.
// unproved(pending #5242)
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
fn to_milliseconds(at: i64) -> i64 {
    at.div_euclid(1_000_000).saturating_mul(1_000_000)
}

/// Whether a text is `true`, in any letter case.
fn says_true(says: &str) -> bool {
    says.eq_ignore_ascii_case("true")
}

/// The boolean a text writes, in any letter case.
fn boolean_written(says: &str) -> Option<bool> {
    says.to_ascii_lowercase().parse::<bool>().ok()
}

/// Every value a text may stand for beside a field whose type nobody gave.
// unproved(pending #5242)
pub(super) fn readings(of: &Val) -> Vec<Term> {
    let mut out = vec![of.term.again()];
    if let Some(says) = of.text() {
        if let Some(at) = instant(says) {
            out.push(Term::constant(Constant::Time(at)));
        }
        if let Some(at) = address(says) {
            out.push(Term::constant(Constant::Ip(at)));
        }
        if let Some(of) = boolean_written(says) {
            out.push(Term::constant(Constant::Bool(of)));
        }
    }
    out
}

/// Whether a text is a date with more than milliseconds, which a `date` and a
/// `date_nanos` read as two.
// unproved(pending #5242)
fn finer(of: &Val) -> bool {
    let Some(says) = of.text() else { return false };
    match instant(says) {
        Some(at) => at.rem_euclid(1_000_000) != 0,
        None => false,
    }
}
