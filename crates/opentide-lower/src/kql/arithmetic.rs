//! `+`, `-`, `*`, `/` and `%` over terms already made.
//!
//! Verus: pending #5243

use opentide_mir::Kind as Is;

use super::convert::{converted, whole_of};
use super::rows::{given, made};
use super::tree::Sign;
use super::types::Type;
use crate::form::{Argument, Boxed, Constant, Term, Why};
use crate::profile::Profile;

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
    (
        made(profile, "arithmetic", row, vec![given(a), given(b)]),
        ty,
    )
}

/// What a dynamic value is converted to beside a value of a type.
const fn taking_part(other: Type) -> Type {
    match other {
        Type::Time | Type::Span => other,
        Type::Int | Type::Long => Type::Long,
        _ => Type::Real,
    }
}

/// The row of the profile for a sign and two types, and what it gives; `None`
/// where KQL has no such operator.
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
const fn counted(number: Type) -> Type {
    match number {
        Type::Int => Type::Long,
        other => other,
    }
}

/// The same for two numbers, which give a number of a type.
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

/// Whether a divisor is a constant that is not 0, as far as it says.
fn never_zero(of: &Term) -> bool {
    match whole_of(of) {
        Some(n) if n != 0 => true,
        _ => match of.as_constant() {
            Some((value, Some(kind))) => match &value.kind {
                // Both zeros are the sign bit alone or nothing.
                Is::Real(bits) => kind == "real" && bits << 1 != 0,
                Is::Str(text) => {
                    kind == "duration"
                        && opentide_mir::duration(text).is_some_and(|nanos| nanos != 0)
                }
                _ => false,
            },
            _ => false,
        },
    }
}

/// An operator on a column whose type nobody gave. KQL converts no operand of
/// one, so the value is what it is: a time, a duration or a number.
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
fn dynamic_as_real(profile: &Profile, of: Term, ty: Type) -> Term {
    if matches!(ty, Type::Dyn) {
        converted(profile, of, ty, Type::Real)
    } else {
        of
    }
}
