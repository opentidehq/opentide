//! Two values compared, over terms already made: `==`, `<`, `in` and `between`.
//! And the two things every test of texts needs: the letter case it folds, and
//! what stays of it where no text can change what it gives.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::convert::{
    begins, beside, cast_constant, converted, has_null, is_plain_value, one_as, text_of, texts_of,
};
use super::types::Type;
use crate::form::{Choice, Constant, Op, Predicate, Term};
use crate::profile::Profile;
use crate::words::{Case, Elements, Truth};

/// A comparison of two values, by its operator.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) enum Relation {
    /// `==`.
    Equal,
    /// `!=` and `<>`.
    Unequal,
    /// `<`.
    Less,
    /// `<=`.
    AtMost,
    /// `>`.
    More,
    /// `>=`.
    AtLeast,
}

/// The comparison that an operator is, `None` for one of texts. `*` beside `==`
/// is searched as a text is.
pub(super) fn relation(written: &str, on_row: bool) -> Option<Relation> {
    if written == "==" {
        if on_row { None } else { Some(Relation::Equal) }
    } else if written == "!=" || written == "<>" {
        Some(Relation::Unequal)
    } else if written == "<" {
        Some(Relation::Less)
    } else if written == "<=" {
        Some(Relation::AtMost)
    } else if written == ">" {
        Some(Relation::More)
    } else if written == ">=" {
        Some(Relation::AtLeast)
    } else {
        None
    }
}

/// `a == b`, `a < b` and their like.
pub(super) fn related(
    profile: &Profile,
    how: Relation,
    left: (Term, Type),
    right: (Term, Type),
    written: &str,
) -> Predicate {
    let op = match how {
        Relation::Equal | Relation::Unequal => Op::Eq(None),
        Relation::Less => Op::Lt,
        Relation::AtMost => Op::Le,
        Relation::More => Op::Gt,
        Relation::AtLeast => Op::Ge,
    };
    let test = compared(profile, left, op, right, written);
    if matches!(how, Relation::Unequal) {
        test.negated()
    } else {
        test
    }
}

/// Two values compared. A dynamic one is first converted to the other's type,
/// and for `==` and `!=` the right side of two types to the left's.
// unproved(pending #5243)
fn compared(
    profile: &Profile,
    left: (Term, Type),
    op: Op,
    right: (Term, Type),
    written: &str,
) -> Predicate {
    let equality = matches!(op, Op::Eq(_));
    let right = if equality {
        real_read_as(profile, left.1, right)
    } else {
        right
    };
    let (left, right) = bools_counted(profile, left, right);
    let (left, right) = spans_counted(left, right);
    let (lt, rt) = (left.1, right.1);
    let (left, right) = alike(profile, left, right, equality);
    // `null == 1` is false and `null != 1` true, but `null == null` and
    // every order with a null are neither.
    let test = if equality {
        let given = if written == "!=" || written == "<>" {
            Truth::True
        } else {
            Truth::False
        };
        let test = Predicate::test(left, op, vec![right], given);
        // A text beside a guid is read as one, and is null where it is none.
        let text_at_right = matches!(rt, Type::Str) && !matches!(lt, Type::Guid);
        if matches!(lt, Type::Str) || text_at_right {
            test
        } else {
            test.both_missing(Truth::Unknown)
        }
    } else {
        Predicate::test(left, op, vec![right], Truth::Unknown)
    };
    let test = if lt.is_loose() || rt.is_loose() {
        test.elements(Elements::Whole)
    } else {
        test
    };
    test.written(written)
}

/// A real at the right of `==` or `!=` is read as a whole number or a `bool` at
/// the left is: `5 == 5.5` and `true == 0.5` hold, `5.5 == 5` does not. A
/// constant with no whole number stays, and equals none.
// unproved(pending #5243)
fn real_read_as(profile: &Profile, left: Type, right: (Term, Type)) -> (Term, Type) {
    let (right, rt) = right;
    if !matches!(rt, Type::Real) {
        return (right, rt);
    }
    if matches!(left, Type::Bool) {
        return (converted(profile, right, rt, Type::Bool), Type::Bool);
    }
    if !left.is_whole() {
        return (right, rt);
    }
    if right.as_constant().is_none() {
        return (converted(profile, right, rt, Type::Long), Type::Long);
    }
    match cast_constant(&right, Type::Long) {
        Some(whole) => (Term::constant(whole), Type::Long),
        None => (right, rt),
    }
}

/// A bool beside a number is 1 or 0.
fn bools_counted(
    profile: &Profile,
    left: (Term, Type),
    right: (Term, Type),
) -> ((Term, Type), (Term, Type)) {
    let ((left, lt), (right, rt)) = (left, right);
    let (left, lt) = if matches!(lt, Type::Bool) && rt.is_number() {
        (converted(profile, left, lt, Type::Long), Type::Long)
    } else {
        (left, lt)
    };
    let (right, rt) = if matches!(rt, Type::Bool) && lt.is_number() {
        (converted(profile, right, rt, Type::Long), Type::Long)
    } else {
        (right, rt)
    };
    ((left, lt), (right, rt))
}

/// A timespan beside a time counts from the year 1, and none a module holds
/// reaches its first time.
fn spans_counted(left: (Term, Type), right: (Term, Type)) -> ((Term, Type), (Term, Type)) {
    let ((left, lt), (right, rt)) = (left, right);
    let (left, lt) = if matches!(lt, Type::Span) && matches!(rt, Type::Time) {
        (year_one(), Type::Time)
    } else {
        (left, lt)
    };
    let (right, rt) = if matches!(rt, Type::Span) && matches!(lt, Type::Time) {
        (year_one(), Type::Time)
    } else {
        (right, rt)
    };
    ((left, lt), (right, rt))
}

/// A time before every time that a module holds.
fn year_one() -> Term {
    Term::constant(Constant::Time(i64::MIN))
}

/// The two sides, one converted where their types differ.
// unproved(pending #5243)
fn alike(
    profile: &Profile,
    left: (Term, Type),
    right: (Term, Type),
    equality: bool,
) -> (Term, Term) {
    let ((left, lt), (right, rt)) = (left, right);
    if lt.is_loose() && !rt.is_loose() {
        (converted(profile, left, lt, beside(rt)), right)
    } else if !lt.is_loose() && rt.is_loose() {
        let right = converted(profile, right, rt, read_beside(lt));
        (left, right)
    } else if lt.is_loose() || lt.is(rt) || (lt.is_number() && rt.is_number()) {
        (left, right)
    } else if matches!(lt, Type::Str) && !equality {
        // Kusto refuses an order of a text and another type.
        (converted(profile, left, lt, beside(rt)), right)
    } else if matches!(lt, Type::Str) && matches!(rt, Type::Guid) && text_of(&right).is_some() {
        // A guid that is written is its text in lower case already.
        (left, right)
    } else if matches!(lt, Type::Str) {
        // `s == 5` compares the texts: `"05"` is not it.
        let right = one_as(profile, right, rt, Type::Str);
        (left, right)
    } else if matches!(rt, Type::Str) {
        let right = converted(profile, right, rt, read_beside(lt));
        (left, right)
    } else {
        (left, right)
    }
}

/// What a text or a dynamic value at the right is read as, beside a value of a
/// type at the left: a guid's is a guid, in any letter case.
// unproved(pending #5243)
fn read_beside(ty: Type) -> Type {
    if matches!(ty, Type::Guid) {
        Type::Guid
    } else {
        beside(ty)
    }
}

/// `a between (b .. c)`: `a >= b and a <= c`.
pub(super) fn between(
    profile: &Profile,
    value: (Term, Type),
    from: (Term, Type),
    to: (Term, Type),
    written: &str,
) -> Predicate {
    let (value, ty) = value;
    // `t between (start .. 1d)` ends a day after its start.
    let to = if matches!(from.1, Type::Time) && matches!(to.1, Type::Span) {
        let end = Term::call("add", vec![from.0.again(), to.0]);
        (end, Type::Time)
    } else {
        to
    };
    let low = compared(profile, (value.again(), ty), Op::Ge, from, ">=");
    let high = compared(profile, (value, ty), Op::Le, to, "<=");
    let within = Predicate::all(vec![low, high]);
    if begins(written, "!") {
        Predicate::not(within).written(written)
    } else {
        within.written(written)
    }
}

/// `a in (…)` and `a !in (…)`: whether it is one of the values.
pub(super) fn among(
    profile: &Profile,
    left: (Term, Type),
    values: Vec<(Term, Type)>,
    written: &str,
) -> Predicate {
    let (left, lt) = left;
    let negated = begins(written, "!");
    let to = match first_sure(&values) {
        Some(ty) => beside(ty),
        None => lt,
    };
    let left = if lt.is_loose() || (matches!(lt, Type::Str) && !matches!(to, Type::Str)) {
        converted(profile, left, lt, to)
    } else {
        left
    };
    let mut of = Vec::with_capacity(values.len());
    for (value, ty) in values {
        of.push(if ty.is_loose() || ty.is_number() == lt.is_number() {
            value
        } else {
            converted(profile, value, ty, beside(lt))
        });
    }
    let missing = if negated { Truth::True } else { Truth::False };
    // A null is neither in a list with a null written in it, nor not in it. A
    // string is never null, and a list beside one has none left.
    let neither = !lt.is_loose() && has_null(&of);
    let test = Predicate::test(left, Op::Eq(None), of, missing);
    let test = if neither {
        test.both_missing(Truth::Unknown)
    } else {
        test
    };
    let test = test.written(written);
    let test = if lt.is_loose() {
        test.elements(Elements::Any)
    } else {
        test
    };
    if negated { test.negated() } else { test }
}

/// The type of the first value that has one type.
fn first_sure(values: &[(Term, Type)]) -> Option<Type> {
    let mut i = 0;
    while i < values.len() {
        if !values[i].1.is_loose() {
            return Some(values[i].1);
        }
        i += 1;
    }
    None
}

/// A test that gives the same whatever is in the texts it reads. One that is
/// more than a column or a constant is still read, so that the module has it.
pub(super) fn settled(
    profile: &Profile,
    tested: (Term, Type),
    values: Vec<Term>,
    gives: bool,
) -> Predicate {
    let mut parts = Vec::new();
    read_anyway(profile, tested, gives, &mut parts);
    for value in values {
        read_anyway(profile, (value, Type::Str), gives, &mut parts);
    }
    if parts.is_empty() {
        Predicate::literal(if gives { Truth::True } else { Truth::False })
    } else if parts.len() == 1 {
        parts.remove(0)
    } else {
        Predicate::all(parts)
    }
}

/// Adds a test that reads a value and gives what is asked, for any but a column
/// or a constant.
fn read_anyway(profile: &Profile, of: (Term, Type), gives: bool, parts: &mut Vec<Predicate>) {
    if is_plain_value(&of.0) {
        return;
    }
    let literal = if gives { Truth::True } else { Truth::False };
    let of = converted(profile, of.0, of.1, Type::Str);
    let every = Op::Contains(Choice::of(Case::Exact));
    let test = Predicate::test(of, every, vec![Term::text("")], literal);
    parts.push(if gives { test } else { test.negated() });
}

/// How a test ignores letter case, from what it compares with. On a text of
/// ASCII, Kusto folds ASCII alone: `contains "kelvin"` is false of a Kelvin
/// sign. Else it compares lower-case letters one by one, which is Unicode's
/// simple folding but for a few letters.
pub(super) fn folds(profile: &Profile, values: &[Term]) -> Choice<Case> {
    let mut ascii = true;
    let mut simple = true;
    let mut i = 0;
    while i < values.len() {
        let Some(texts) = texts_of(&values[i]) else {
            return either_case(profile);
        };
        ascii = ascii && all_ascii(&texts);
        simple = simple && all_simple(&texts);
        i += 1;
    }
    if ascii {
        Choice::of(Case::Ascii)
    } else if simple {
        Choice::of(Case::Simple)
    } else {
        either_case(profile)
    }
}

/// A folding that is not known.
fn either_case(profile: &Profile) -> Choice<Case> {
    let why = profile.unknown("letter-case");
    Choice::open(&why, Case::Ascii, Case::Simple)
}

/// Whether every character of these texts is of ASCII.
fn all_ascii(texts: &[&str]) -> bool {
    let mut i = 0;
    while i < texts.len() {
        for c in texts[i].chars() {
            if c as u32 > 0x7f {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Whether simple folding does for every character of these texts.
fn all_simple(texts: &[&str]) -> bool {
    let mut i = 0;
    while i < texts.len() {
        for c in texts[i].chars() {
            if !folds_simply(c) {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Whether Unicode's simple folding joins a letter with just those that Kusto's
/// lower case joins it with.
fn folds_simply(c: char) -> bool {
    if c.is_ascii() {
        return !matches!(c, 'k' | 'K' | 's' | 'S');
    }
    let mut lower = c.to_lowercase();
    let (Some(low), None) = (lower.next(), lower.next()) else {
        return false;
    };
    let mut upper = low.to_uppercase();
    let (Some(up), None) = (upper.next(), upper.next()) else {
        return false;
    };
    // The letters that share their capital with another small one.
    !matches!(
        low,
        'σ' | 'ς' | 'μ' | 'å' | 'ω' | 'β' | 'ε' | 'θ' | 'ι' | 'κ' | 'π' | 'ρ' | 'φ' | 'ṡ'
    ) && (up == c || low == c)
}
