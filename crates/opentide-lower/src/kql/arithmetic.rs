//! `+`, `-`, `*`, `/` and `%` over terms already made.
//!
//! An operator of two sides of a known type is what KQL's meaning says of
//! it. A chain, a loose side and a divisor that a constant decides are pending
//! #5243.
//!
//! Verus: pending #5243

use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

use super::convert::{converted, whole_of};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{arithmetic_row, asks, sum};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, loose, number_type, result_type, whole_type};
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
use super::rows::{given, made};
use super::tree::Sign;
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, worth_any};

verus! {

/// Whether a value of a type says which it is.
pub(super) open spec fn typed(t: Type) -> bool {
    !loose(t)
}

/// Whether KQL has a sign for two known types.
pub(super) open spec fn has_operator(sign: Sign, a: Type, b: Type) -> bool {
    ||| number_type(a) && number_type(b)
    ||| sign == Sign::Plus && (a == Type::Time && b == Type::Span || a == Type::Span && (b
        == Type::Time || b == Type::Span))
    ||| sign == Sign::Minus && (a == Type::Time && (b == Type::Time || b == Type::Span) || a
        == Type::Span && b == Type::Span)
    ||| sign == Sign::Times && (a == Type::Span && number_type(b) || b == Type::Span && number_type(
        a,
    ))
    ||| sign == Sign::Over && a == Type::Span && (b == Type::Span || number_type(b))
}

/// Whether the row of an operator is the same whatever the divisor is.
pub(super) open spec fn any_divisor(sign: Sign, a: Type, b: Type) -> bool {
    sign == Sign::Over ==> whole_type(a) && whole_type(b) || a == Type::Span && b != Type::Span
}

} // verus!

// unproved(pending #5243): long sums of whole numbers are added in pairs, where
// the meaning adds from the left
/// `a + b - c`, `a * b / c`, from the left: `signs` holds the one before each
/// part but the first.
pub(super) fn chained(
    profile: &Profile,
    mut all: Vec<(Term, Type)>,
    signs: &[Sign],
) -> (Term, Type) {
    // Whole numbers add up in any order, so many of them need not nest deep.
    if adds_alone(signs) && all_whole(&all) {
        while all.len() > 2 {
            all = halved(profile, all);
        }
    }
    if all.is_empty() {
        return (Term::constant(Constant::Missing), Type::Unknown);
    }
    let mut sofar = all.remove(0);
    let mut n = 0;
    // Past so many the expression nests too deep, and `expr` makes it a box.
    while !all.is_empty() && n < signs.len() && n < super::DEEPEST {
        let right = all.remove(0);
        sofar = operated(profile, sofar, signs[n], right);
        n += 1;
    }
    sofar
}

// unproved(pending #5243)
/// Whether every sign is `+`.
fn adds_alone(signs: &[Sign]) -> bool {
    let mut i = 0;
    while i < signs.len() {
        if !matches!(signs[i], Sign::Plus) {
            return false;
        }
        i += 1;
    }
    true
}

// unproved(pending #5243)
/// Whether every value is a whole number.
fn all_whole(all: &[(Term, Type)]) -> bool {
    let mut i = 0;
    while i < all.len() {
        if !all[i].1.is_whole() {
            return false;
        }
        i += 1;
    }
    true
}

// unproved(pending #5243)
/// The sums of each two.
fn halved(profile: &Profile, all: Vec<(Term, Type)>) -> Vec<(Term, Type)> {
    let mut sums = Vec::new();
    let mut left: Option<(Term, Type)> = None;
    for one in all {
        match left.take() {
            Some(first) => sums.push(operated(profile, first, Sign::Plus, one)),
            None => left = Some(one),
        }
    }
    if let Some(last) = left {
        sums.push(last);
    }
    sums
}

/// One operator on two values.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        typed(left.1) && typed(right.1) && has_operator(sign, left.1, right.1) ==> {
            &&& plainly(r.0.formal())
            &&& r.1 == result_type(sign, left.1, right.1)
            &&& any_divisor(sign, left.1, right.1) ==> forall|
                q: Asked,
                w: World,
                at: Scope,
                a: Comes,
                b: Comes,
            |
                #![trigger asks(q, w, at), worth_any(w, left.0, at, a), worth_any(w, right.0, at, b)]
                q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, left.0, at, a)
                    && worth_any(w, right.0, at, b) ==> worth_any(
                    w,
                    r.0,
                    at,
                    sum(q, sign, a, left.1, b, right.1, constant_in(right.0)),
                )
        },
)]
pub(super) fn operated(
    profile: &Profile,
    left: (Term, Type),
    sign: Sign,
    right: (Term, Type),
) -> (Term, Type) {
    let ((a, at), (b, bt)) = (left, right);
    if matches!(at, Type::Unknown) || matches!(bt, Type::Unknown) {
        return untyped(profile, (a, at), sign, (b, bt));
    }
    // A dynamic value takes part as the number, or the time, it is.
    let (a, at) = if at.is_loose() {
        let to = taking_part(bt);
        (converted(profile, a, at, to), to)
    } else {
        (a, at)
    };
    let (b, bt) = if bt.is_loose() {
        let to = taking_part(at);
        (converted(profile, b, bt, to), to)
    } else {
        (b, bt)
    };
    proof_decl! {
        let ghost (first, second) = (a, b);
    }
    let Some((row, ty)) = row_for(sign, at, bt) else {
        let args = vec![Argument::Of(a), Argument::Of(b)];
        let of = Boxed::new(sign.text(), Why::Unsupported, args);
        return (Term::boxed(of), Type::Unknown);
    };
    // Nothing divides by a constant that is not 0 and gives no number.
    let row = if row == "divide::real" && never_zero(&b) {
        "divide::real::constant"
    } else {
        row
    };
    let both = vec![given(a), given(b)];
    proof_decl! { let ghost all = both@; }
    let term = made(profile, "arithmetic", row, both);
    proof! {
        if typed(left.1) && typed(right.1) && has_operator(sign, left.1, right.1) && any_divisor(
            sign,
            left.1,
            right.1,
        ) {
            reveal_strlit("divide::real");
            reveal_strlit("divide::long");
            reveal_strlit("divide::timespan");
            reveal_strlit("add");
            reveal_strlit("subtract");
            reveal_strlit("multiply");
            reveal_strlit("modulo");
            assert forall|q: Asked, w: World, at: Scope, x: Comes, y: Comes|
                #![trigger asks(q, w, at), worth_any(w, first, at, x), worth_any(w, second, at, y)]
                q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, first, at, x)
                    && worth_any(w, second, at, y) implies worth_any(
                w,
                term,
                at,
                sum(q, sign, x, left.1, y, right.1, constant_in(second)),
            ) by {
                let args = seq![x, y];
                assert(all.len() == 2 && all[0].term == first && all[1].term == second);
                assert(crate::kql::rows::all_given(w, at, all, args));
                let row_name = arithmetic_row(sign, left.1, right.1, false);
                assert(row@ == row_name);
                assert(row_name == arithmetic_row(
                    sign,
                    left.1,
                    right.1,
                    crate::kql::meaning::values::nonzero(constant_in(second)),
                ));
            }
        }
    }
    (term, ty)
}

/// What a dynamic value is converted to beside a value of a type.
// unproved(pending #5243): the meaning reads a loose side as the other's type,
// this an `int` as a `long`
#[verus_verify]
const fn taking_part(other: Type) -> Type {
    match other {
        Type::Time | Type::Span => other,
        Type::Int | Type::Long => Type::Long,
        _ => Type::Real,
    }
}

/// The row of the profile for a sign and two types, and what it gives; `None`
/// where KQL has no such operator.
#[verus_spec(r =>
    ensures
        typed(a) && typed(b) ==> (r is Some <==> has_operator(sign, a, b)),
        typed(a) && typed(b) ==> (r matches Some((row, ty)) ==> ty == result_type(sign, a, b) && (
        any_divisor(sign, a, b) ==> row@ == arithmetic_row(sign, a, b, false))),
)]
fn row_for(sign: Sign, a: Type, b: Type) -> Option<(&'static str, Type)> {
    Some(match (sign, a, b) {
        (Sign::Plus, Type::Time, Type::Span) | (Sign::Plus, Type::Span, Type::Time) => {
            ("add", Type::Time)
        }
        (Sign::Plus, Type::Span, Type::Span) => ("add", Type::Span),
        (Sign::Minus, Type::Time, Type::Time) | (Sign::Minus, Type::Span, Type::Span) => {
            ("subtract", Type::Span)
        }
        (Sign::Minus, Type::Time, Type::Span) => ("subtract", Type::Time),
        (Sign::Times, Type::Span, n) if n.is_number() => ("multiply", Type::Span),
        (Sign::Times, n, Type::Span) if n.is_number() => ("multiply", Type::Span),
        (Sign::Over, Type::Span, Type::Span) => ("divide::real", Type::Real),
        (Sign::Over, Type::Span, n) if n.is_number() => ("divide::timespan", Type::Span),
        _ if a.is_number() && b.is_number() => of_numbers(sign, counted(a.or(b))),
        _ => return None,
    })
}

/// The type that arithmetic of a number's type gives: of two `int`s a `long`.
#[verus_spec(r =>
    ensures
        r == if number == Type::Int {
            Type::Long
        } else {
            number
        },
)]
const fn counted(number: Type) -> Type {
    match number {
        Type::Int => Type::Long,
        other => other,
    }
}

/// The same for two numbers, which give a number of a type.
#[verus_spec(r =>
    ensures
        r.1 == number,
        r.0@ == match sign {
            Sign::Plus => "add"@,
            Sign::Minus => "subtract"@,
            Sign::Times => "multiply"@,
            Sign::Over => if number == Type::Real {
                "divide::real"@
            } else {
                "divide::long"@
            },
            Sign::Modulo => "modulo"@,
        },
)]
fn of_numbers(sign: Sign, number: Type) -> (&'static str, Type) {
    let row = match sign {
        Sign::Plus => "add",
        Sign::Minus => "subtract",
        Sign::Times => "multiply",
        Sign::Over if matches!(number, Type::Real) => "divide::real",
        Sign::Over => "divide::long",
        Sign::Modulo => "modulo",
    };
    (row, number)
}

// unproved(pending #5243)
/// Whether a divisor is a constant that is not 0, as far as it says.
#[verus_verify]
fn never_zero(of: &Term) -> bool {
    match whole_of(of) {
        Some(n) if n != 0 => true,
        _ => match of.as_constant() {
            Some((value, Some(kind))) => match &value.kind {
                // Both zeros are the sign bit alone or nothing.
                Is::Real(bits) => kind == "real" && bits << 1 != 0,
                Is::Str(text) if kind == "duration" => {
                    matches!(opentide_mir::duration(text), Some(nanos) if nanos != 0)
                }
                _ => false,
            },
            _ => false,
        },
    }
}

/// An operator on a column whose type nobody gave. KQL converts no operand of
/// one, so the value is what it is: a time, a duration or a number.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        plainly(r.0.formal()),
)]
fn untyped(profile: &Profile, left: (Term, Type), sign: Sign, right: (Term, Type)) -> (Term, Type) {
    let (at, bt) = (left.1, right.1);
    let a = dynamic_as_real(profile, left.0, at);
    let b = dynamic_as_real(profile, right.0, bt);
    let (row, ty) = match (sign, at, bt) {
        (Sign::Plus, Type::Time, _) | (Sign::Plus, _, Type::Time) => ("add", Type::Time),
        (Sign::Minus, _, Type::Time) => ("subtract", Type::Span),
        (Sign::Plus, ..) => ("add", Type::Unknown),
        (Sign::Minus, ..) => ("subtract", Type::Unknown),
        (Sign::Times, Type::Span, _) | (Sign::Times, _, Type::Span) => ("multiply", Type::Span),
        (Sign::Times, ..) => ("multiply", Type::Unknown),
        (Sign::Over, _, Type::Span) => ("divide::real::constant", Type::Real),
        (Sign::Over, ..) => ("divide::unknown", Type::Unknown),
        (Sign::Modulo, ..) => ("modulo", Type::Unknown),
    };
    (
        made(profile, "arithmetic", row, vec![given(a), given(b)]),
        ty,
    )
}

/// A dynamic value as the number it is, any other as it is.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
)]
fn dynamic_as_real(profile: &Profile, of: Term, ty: Type) -> Term {
    if matches!(ty, Type::Dyn) {
        converted(profile, of, ty, Type::Real)
    } else {
        of
    }
}
