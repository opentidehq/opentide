//! Two values compared, over terms already made: `==`, `<`, `in` and `between`.
//! And the two things every test of texts needs: the letter case it folds, and
//! what stays of it where no text can change what it gives.
//!

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, both, each as each_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth as Said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case as MeansCase, Fraction, Kind};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::is_ascii_chars;

#[cfg(verus_keep_ghost)]
use super::meaning::texts::{
    Member, among as among_of, equals_member, listed_members, of_members, set_box, spread_all,
};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    as_written, asks, both_of, compared as compared_values, compared_sides, compared_to,
    converted as value_converted, equality, left_as, met, order_op, pair, read_constant, read_side,
    related as related_values,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, loose, number_type, whole_type};
#[cfg(verus_keep_ghost)]
use super::own::constant_text;
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_int};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, compares, each, lemma_plain_options, lemma_test, plainly, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, all_of, any_of, comes_to, drawn, joined_any, lemma_all_comes, lemma_dressed_may,
    lemma_not_comes, may_be, not_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_constant_worth_any, lemma_test_may_be, lemma_wider_may_be, lemma_wider_worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, tried, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::value_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, said, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quantor, Word as _};

use opentide_mir::Kind as Is;

use super::convert::{
    begins, beside, cast_constant, converted, has_null, is_plain_value, one_as, text_of, texts_of,
    whole_of,
};
use super::types::Type;
use crate::form::{Choice, Constant, Duration, Op, Predicate, Term};
use crate::profile::Profile;
use crate::words::{As, Case, Elements, Truth};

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
#[verus_spec(r =>
    ensures
        r == (if on_row && written@ == "=="@ { None } else { relation_of(written@) }),
)]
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
#[verus_spec(r =>
    requires
        relation_of(written@) == Some(how),
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
            #![trigger asks(q, w, at), worth_any(w, left.0, at, a), worth_any(w, right.0, at, b)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, left.0, at, a) && worth_any(w, right.0, at, b)
                && said_of2(q, written@, a, left.1, b, right.1, left.0, right.0) ==> may_be(
                w,
                r,
                at,
                compared_sides(q, written@, a, left.1, constant_in(left.0), b, right.1, constant_in(right.0)),
            ),
)]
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
    proof! { lemma_written_op(written@, how, op); }
    proof_decl! { let ghost given = (left, right); }
    let (left, right) = if matches!(how, Relation::Equal | Relation::Unequal) {
        ticks_read(profile, left, right)
    } else {
        (left, right)
    };
    proof_decl! { let ghost read = (left, right); }
    let test = compared(profile, left, op, right, written);
    proof_decl! { let ghost made = test; }
    let r = if matches!(how, Relation::Unequal) {
        test.negated()
    } else {
        test
    };
    proof! {
        assert(turned(written@, made, r));
        assert forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
            #![trigger asks(q, w, at), worth_any(w, given.0.0, at, a), worth_any(w, given.1.0, at, b)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, given.0.0, at, a) && worth_any(w, given.1.0, at, b)
                && said_of2(q, written@, a, given.0.1, b, given.1.1, given.0.0, given.1.0) implies may_be(
                w,
                r,
                at,
                compared_sides(q, written@, a, given.0.1, constant_in(given.0.0), b, given.1.1, constant_in(given.1.0)),
            ) by {
            assert(read == given);
            lemma_compared(q, w, at, written@, read.0, read.1, made, r, a, b);
        }
    }
    r
}

/// `==` and `!=` of a datetime or a timespan with a number compare ticks of 100
/// ns, a datetime's from the year 1. A constant number is written as a time or a
/// length; beside a number that is computed, the time or length is counted.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        plainly(r.0.0.formal()),
        plainly(r.1.0.formal()),
        !counts_ticks(left.1, right.1) ==> r.0 == left && r.1 == right,
)]
fn ticks_read(
    profile: &Profile,
    left: (Term, Type),
    right: (Term, Type),
) -> ((Term, Type), (Term, Type)) {
    let ((left, lt), (right, rt)) = (left, right);
    if matches!(lt, Type::Time | Type::Span) && rt.is_number() {
        // A real at the right is cut, as beside a whole number.
        let (right, rt) = real_read_as(profile, Type::Long, (right, rt));
        if right.as_constant().is_none() {
            return ((ticks_of(&left, lt), Type::Long), (right, rt));
        }
        match of_ticks(&right, lt) {
            Some(read) => ((left, lt), (read, lt)),
            None => ((left, lt), (right, rt)),
        }
    } else if matches!(rt, Type::Time | Type::Span) && lt.is_number() {
        if left.as_constant().is_none() {
            return ((left, lt), (ticks_of(&right, rt), Type::Long));
        }
        match of_ticks(&left, rt) {
            Some(read) => ((read, rt), (right, rt)),
            None => ((left, lt), (right, rt)),
        }
    } else {
        ((left, lt), (right, rt))
    }
}

/// The ticks from the year 1 to 1970.
#[verus_verify]
const TICKS_TO_1970: i64 = 621_355_968_000_000_000;

/// A constant number of ticks as a time or a length. `None` for one that is no
/// whole number, or past what a module holds.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> plainly(x.formal()),
)]
fn of_ticks(number: &Term, to: Type) -> Option<Term> {
    let time = matches!(to, Type::Time);
    let before = if time { TICKS_TO_1970 } else { 0 };
    let ticks = whole_ticks(number)?;
    let nanos = ticks.checked_sub(before)?.checked_mul(100)?;
    Some(Term::constant(if time {
        Constant::Time(nanos)
    } else {
        Constant::Duration(Duration(nanos))
    }))
}

/// A time or a length as its number of ticks.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
)]
fn ticks_of(of: &Term, from: Type) -> Term {
    let time = matches!(from, Type::Time);
    let length = if time {
        let start = Term::constant(Constant::Time(0));
        Term::call("subtract", vec![of.again(), start])
    } else {
        of.again()
    };
    let tick = Term::constant(Constant::Duration(Duration(100)));
    let ticks = Term::call("divide", vec![length, tick]).with("result", "truncate");
    if time {
        let before = Term::constant(Constant::Int(TICKS_TO_1970));
        Term::call("add", vec![ticks, before])
    } else {
        ticks
    }
}

/// The whole number that a constant is: an integer, or a real without a fraction.
#[verus_spec(r =>
    ensures
        constant_int(*number) matches Some(n) ==> r == Some(n as i64),
)]
fn whole_ticks(number: &Term) -> Option<i64> {
    if let Some(whole) = whole_of(number) {
        return Some(whole);
    }
    let Some((value, None)) = number.as_constant() else {
        return None;
    };
    match value.kind {
        Is::Real(bits) if has_no_fraction(bits) => match cast_constant(number, Type::Long) {
            Some(Constant::Int(whole)) => Some(whole),
            _ => None,
        },
        _ => None,
    }
}

/// Whether the real number of these bits has no fraction.
// unproved(library): `f64::fract` has no specification. Trusted: claims nothing.
#[verus_verify(external_body)]
fn has_no_fraction(bits: u64) -> bool {
    f64::from_bits(bits).fract() == 0.0
}

/// Two values compared. A dynamic one is first converted to the other's type,
/// and for `==` and `!=` the right side of two types to the left's.
///
/// What it gives is said only where [`said_of2`] holds: where the code is not
/// known to differ.
#[verus_spec(r =>
    requires
        op_of(op, written@),
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        compared_says(profile.says().rows, written@, left, right, r),
)]
#[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
fn compared(
    profile: &Profile,
    left: (Term, Type),
    op: Op,
    right: (Term, Type),
    written: &str,
) -> Predicate {
    let equality = matches!(op, Op::Eq(_));
    proof_decl! {
        let ghost (x0, ta) = left;
        let ghost (y0, tb) = right;
        let ghost eq = equality;
    }
    let right = if equality {
        real_read_as(profile, left.1, right)
    } else {
        right
    };
    proof_decl! { let ghost y1 = right.0; }
    let (left, right) = bools_counted(profile, left, right);
    proof_decl! {
        let ghost x2 = left.0;
        let ghost y2 = right.0;
        let ghost lt2 = left.1;
        let ghost rt2 = right.1;
    }
    let (left, right) = spans_counted(left, right);
    let (lt, rt) = (left.1, right.1);
    proof_decl! {
        let ghost x3 = left.0;
        let ghost y3 = right.0;
    }
    let (left, right) = alike(profile, left, right, equality);
    proof_decl! {
        let ghost x4 = left;
        let ghost y4 = right;
    }
    // `null == 1` is false and `null != 1` true, but `null == null` and
    // every order with a null are neither.
    proof_decl! {
        let ghost how = means_op(op);
        let ghost whole = loose(ta) || loose(tb);
        let ghost miss: Truth = if unequal(written@) { Truth::True } else if eq { Truth::False } else { Truth::Unknown };
        let ghost texts = eq && texts_test(ta, tb);
        let ghost both: Truth = if eq && !texts { Truth::Unknown } else { miss };
        let ghost first: formal::Json;
        let ghost second: formal::Json;
    }
    let values = vec![right];
    proof! { assert(values@ =~= seq![y4]); }
    let test = if equality {
        proof! {
            reveal_strlit("!=");
            reveal_strlit("<>");
        }
        let given = if written == "!=" || written == "<>" {
            Truth::True
        } else {
            Truth::False
        };
        let test = Predicate::test(left, op, values, given);
        proof! { first = test.formal(); }
        // A text beside another type is read as that type, and is null where it
        // is none. Beside a dynamic value it stays a text, which is never null.
        let text_at_right = matches!(rt, Type::Str) && lt.is_loose();
        if matches!(lt, Type::Str) || text_at_right {
            proof! { second = test.formal(); }
            test
        } else {
            let test = test.both_missing(Truth::Unknown);
            proof! { second = test.formal(); }
            test
        }
    } else {
        let test = Predicate::test(left, op, values, Truth::Unknown);
        proof! {
            first = test.formal();
            second = test.formal();
        }
        test
    };
    let test = if lt.is_loose() || rt.is_loose() {
        test.elements(Elements::Whole)
    } else {
        test
    };
    proof_decl! { let ghost third = test.formal(); }
    let r = test.written(written);
    proof! {
        reveal(compared_says);
        assert forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes, r2: Predicate|
            #![trigger asks(q, w, at), worth_any(w, x0, at, a), worth_any(w, y0, at, b), turned(written@, r, r2)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, x0, at, a) && worth_any(w, y0, at, b) && turned(
                written@,
                r,
                r2,
            ) && said_of2(q, written@, a, ta, b, tb, x0, y0) implies may_be(
                w,
                r2,
                at,
                compared_sides(q, written@, a, ta, constant_in(x0), b, tb, constant_in(y0)),
            ) by {
            lemma_eq_of_written(op, written@);
            let negated = unequal(written@);
            let ca = constant_in(x0);
            let cb = constant_in(y0);
            // What each side comes to.
            let a4 = left_out(q, a, ta, tb, eq, ca);
            let b4 = right_out(q, b, ta, tb, eq, cb, (constant_text(y0) is Some));
            lemma_no_brought(q, written@, a, ta, b, tb);
            if brought_of(q, written@, a, ta, b, tb) is None {
                lemma_anything(w, r2, at, compared_sides(q, written@, a, ta, ca, b, tb, cb), written@, q, a, ta, b, tb, ca, cb);
            } else {
                lemma_spans_none(q, written@, a, ta, b, tb);
                assert(x3 == x2 && y3 == y2);
                assert(worth_any(w, x4, at, a4) && worth_any(w, y4, at, b4));
                let shaped = shape(how, miss, both, whole, negated);
                lemma_dressed_keys(r.formal(), third);
                lemma_sides(w, r2, x4, y4, first, second, third, r.formal(), op, how, miss, both, whole, negated, at, a4, b4);
                lemma_close_sides(q, written@, a, ta, b, tb, a4, b4, shaped, how, miss, both, whole, negated, x0, y0, (constant_text(y0) is Some));
                lemma_wider_may_be(w, r2, at, tried(w.env, w.module.tokenizers, shaped, a4, seq![b4]), compared_sides(q, written@, a, ta, ca, b, tb, cb));
            }
        }
    }
    r
}

/// A real at the right of `==` or `!=` is read as a whole number or a `bool` at
/// the left is: `5 == 5.5` and `true == 0.5` hold, `5.5 == 5` does not. A real
/// constant is read by the same conversion as any other real.
#[verus_spec(r =>
    requires
        plainly(right.0.formal()),
    ensures
        plainly(r.0.formal()),
        right.1 != Type::Real || !(left == Type::Bool || whole_type(left)) ==> r == right,
        right.1 == Type::Real && left == Type::Bool ==> r.1 == Type::Bool,
        right.1 == Type::Real && whole_type(left) ==> r.1 == Type::Long,
        forall|q: Asked, w: World, at: Scope, b: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, right.0, at, b) ==> {
                &&& right.1 == Type::Real && left == Type::Bool ==> worth_any(w, r.0, at, conv(q, b, Type::Real, Type::Bool, constant_in(right.0)))
                &&& right.1 == Type::Real && whole_type(left) ==> worth_any(w, r.0, at, conv(q, b, Type::Real, Type::Long, constant_in(right.0)))
            },
)]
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
    (converted(profile, right, rt, Type::Long), Type::Long)
}

/// A bool beside a number is 1 or 0.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        plainly(r.0.0.formal()),
        plainly(r.1.0.formal()),
        r.0.1 == counted_left(left.1, right.1),
        r.1.1 == counted_right(counted_left(left.1, right.1), right.1),
        r.0.1 == left.1 ==> r.0.0 == left.0,
        r.1.1 == right.1 ==> r.1.0 == right.0,
        forall|q: Asked, w: World, at: Scope, a: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, left.0, at, a) && r.0.1 != left.1
                ==> worth_any(w, r.0.0, at, conv(q, a, Type::Bool, Type::Long, constant_in(left.0))),
        forall|q: Asked, w: World, at: Scope, b: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, right.0, at, b) && r.1.1 != right.1
                ==> worth_any(w, r.1.0, at, conv(q, b, Type::Bool, Type::Long, constant_in(right.0))),
)]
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
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        plainly(r.0.0.formal()),
        plainly(r.1.0.formal()),
        r.0.1 == (if left.1 == Type::Span && right.1 == Type::Time { Type::Time } else { left.1 }),
        r.1.1 == (if right.1 == Type::Span && (left.1 == Type::Span || left.1 == Type::Time) && !(left.1 == Type::Span && right.1 != Type::Time) { Type::Time } else { right.1 }),
        !(left.1 == Type::Span && right.1 == Type::Time) ==> r.0 == left,
        !(left.1 == Type::Time && right.1 == Type::Span) ==> r.1 == right,
)]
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
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
)]
fn year_one() -> Term {
    Term::constant(Constant::Time(i64::MIN))
}

/// The two sides, one converted where their types differ.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(right.0.formal()),
    ensures
        plainly(r.0.formal()),
        plainly(r.1.formal()),
        forall|q: Asked, w: World, at: Scope, a: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, left.0, at, a) ==> {
                &&& loose(left.1) && !loose(right.1) ==> worth_any(w, r.0, at, conv(q, a, left.1, read_beside_of(right.1), constant_in(left.0)))
                &&& !loose(left.1) && loose(right.1) ==> worth_any(w, r.0, at, a)
                &&& !(left.1 == Type::Str && !equality && !loose(right.1) && right.1 != Type::Str) && !(loose(left.1) && !loose(right.1)) ==> worth_any(w, r.0, at, a)
            },
        forall|q: Asked, w: World, at: Scope, b: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, right.0, at, b) ==> {
                &&& loose(left.1) && !loose(right.1) ==> worth_any(w, r.1, at, b)
                &&& !loose(left.1) && loose(right.1) ==> worth_any(w, r.1, at, conv(q, b, right.1, read_beside_of(left.1), constant_in(right.0)))
                &&& (loose(left.1) && loose(right.1)) || left.1 == right.1 || (number_type(left.1) && number_type(right.1)) ==> worth_any(w, r.1, at, b)
                &&& left.1 == Type::Str && !equality && !loose(right.1) && right.1 != Type::Str ==> worth_any(w, r.1, at, b)
                &&& left.1 == Type::Str && equality && right.1 == Type::Guid && (constant_text(right.0) is Some) ==> worth_any(w, r.1, at, b)
                &&& left.1 == Type::Str && equality && !loose(right.1) && right.1 != Type::Str && !(right.1 == Type::Guid && (constant_text(right.0) is Some))
                        && !real_constant(right.0, right.1)
                        ==> worth_any(w, r.1, at, conv(q, b, right.1, Type::Str, constant_in(right.0)))
                &&& left.1 != Type::Str && !loose(left.1) && right.1 == Type::Str ==> worth_any(w, r.1, at, conv(q, b, right.1, read_beside_of(left.1), constant_in(right.0)))
                &&& left.1 != Type::Str && !loose(left.1) && !loose(right.1) && right.1 != Type::Str ==> worth_any(w, r.1, at, b)
            },
)]
fn alike(
    profile: &Profile,
    left: (Term, Type),
    right: (Term, Type),
    equality: bool,
) -> (Term, Term) {
    let ((left, lt), (right, rt)) = (left, right);
    if lt.is_loose() && !rt.is_loose() {
        (converted(profile, left, lt, read_beside(rt)), right)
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

/// What a text or a dynamic value is read as beside a value of another type:
/// a guid's is a guid, in any letter case. A text at the left stays a text.
#[verus_spec(r =>
    ensures
        r == read_beside_of(ty),
)]
fn read_beside(ty: Type) -> Type {
    if matches!(ty, Type::Guid) {
        Type::Guid
    } else {
        beside(ty)
    }
}

/// `a between (b .. c)`: `a >= b and a <= c`.
///
/// Not said of a span that ends a range of times. The code adds it by `add`,
/// and KQL's meaning by a row of the profile, of which nothing is known; and
/// the code adds only after a start that is a time, where KQL's meaning also
/// adds after a loose one.
#[verus_spec(r =>
    requires
        written@ == "between"@ || written@ == "!between"@,
        plainly(value.0.formal()),
        plainly(from.0.formal()),
        plainly(to.0.formal()),
    ensures
        forall|q: Asked, w: World, at: Scope, a: Comes, lo: Comes, hi: Comes|
            #![trigger asks(q, w, at), worth_any(w, value.0, at, a), worth_any(w, from.0, at, lo), worth_any(w, to.0, at, hi)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, value.0, at, a) && worth_any(w, from.0, at, lo) && worth_any(w, to.0, at, hi)
                && !(to.1 == Type::Span && (value.1 == Type::Time || from.1 == Type::Time))
                && said_of2(q, ">="@, a, value.1, lo, from.1, value.0, from.0)
                && said_of2(q, "<="@, a, value.1, hi, to.1, value.0, to.0)
                ==> may_be(
                w,
                r,
                at,
                between_may(q, written@, a, value.1, constant_in(value.0), lo, from.1, constant_in(from.0), hi, to.1, constant_in(to.0)),
            ),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(super) fn between(
    profile: &Profile,
    value: (Term, Type),
    from: (Term, Type),
    to: (Term, Type),
    written: &str,
) -> Predicate {
    let (value, ty) = value;
    proof_decl! {
        let ghost x = value;
        let ghost y = from.0;
        let ghost z = to.0;
        let ghost thi = to.1;
        let ghost tlo = from.1;
    }
    // `t between (start .. 1d)` ends a day after its start.
    let to = if matches!(from.1, Type::Time) && matches!(to.1, Type::Span) {
        let end = Term::call("add", vec![from.0.again(), to.0]);
        (end, Type::Time)
    } else {
        to
    };
    proof_decl! {
        let ghost z2 = to.0;
        let ghost thi2 = to.1;
    }
    proof! {
        reveal_strlit(">=");
        reveal_strlit("<=");
        reveal_strlit("!");
        reveal_strlit("between");
        reveal_strlit("!between");
        reveal_strlit("!=");
        reveal_strlit("<>");
    }
    let again = value.again();
    proof_decl! { let ghost x2 = again; }
    proof_decl! {
        let ghost under = (again, ty);
        let ghost upper = (value, ty);
        let ghost bottom = from;
        let ghost top = to;
    }
    let low = compared(profile, (again, ty), Op::Ge, from, ">=");
    let high = compared(profile, (value, ty), Op::Le, to, "<=");
    proof_decl! {
        let ghost lowest = low;
        let ghost highest = high;
    }
    let parts = vec![low, high];
    proof! { assert(parts@ =~= seq![lowest, highest]); }
    let within = Predicate::all(parts);
    proof_decl! { let ghost all = within; }
    let negated = begins(written, "!");
    proof! {
        assert(negated == (written@ == "!between"@)) by {
            if written@ == "between"@ {
                assert(written@.take(1)[0] != "!"@[0]);
            } else {
                assert(written@.take(1) =~= "!"@);
            }
        }
    }
    proof_decl! { let ghost mut inner = all; }
    let r = if negated {
        let not = Predicate::not(within);
        proof! { inner = not; }
        not.written(written)
    } else {
        within.written(written)
    };
    proof! {
        assert forall|q: Asked, w: World, at: Scope, a: Comes, lo: Comes, hi: Comes|
            #![trigger asks(q, w, at), worth_any(w, x, at, a), worth_any(w, y, at, lo), worth_any(w, z, at, hi)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, x, at, a) && worth_any(w, y, at, lo) && worth_any(w, z, at, hi)
                && !(thi == Type::Span && (ty == Type::Time || tlo == Type::Time))
                && said_of2(q, ">="@, a, ty, lo, tlo, x, y)
                && said_of2(q, "<="@, a, ty, hi, thi, x, z)
            implies may_be(w, r, at, between_may(q, written@, a, ty, constant_in(x), lo, tlo, constant_in(y), hi, thi, constant_in(z))) by {
            assert(z2 == z && thi2 == thi);
            let first = compared_sides(q, ">="@, a, ty, constant_in(x), lo, tlo, constant_in(y));
            let second = compared_sides(q, "<="@, a, ty, constant_in(x), hi, thi, constant_in(z));
            assert(worth_any(w, x2, at, a));
            assert(turned(">="@, lowest, lowest));
            assert(turned("<="@, highest, highest));
            lemma_compared(q, w, at, ">="@, under, bottom, lowest, lowest, a, lo);
            lemma_compared(q, w, at, "<="@, upper, top, highest, highest, a, hi);
            lemma_within(w, at, lowest, highest, all, inner, r, negated, first, second);
        }
    }
    r
}

/// `a in (…)` and `a !in (…)`: whether it is one of the values.
///
/// What it gives is said of one text that the query writes, beside a tested
/// text with no list in it: [`among_one`]. The other lists are said of nothing
/// yet.
// unproved(pending #5243): KQL compares each member by its own type, and reads
// the left side anew for each; one test converts the left side once, by the
// first member that has one type, and has one `elements` and `missing` for all.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).0.formal()),
    ensures
        values@.len() == 1 && (written@ == "in"@ || written@ == "!in"@) ==> forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
            #![trigger asks(q, w, at), worth_any(w, left.0, at, a), worth_any(w, values@[0].0, at, just(Value::Str(s)))]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, left.0, at, a)
                && worth_any(w, values@[0].0, at, just(Value::Str(s)))
                && left.1 == Type::Str && values@[0].1 == Type::Str
                && constant_in(values@[0].0) == Some(Value::Str(s)) && no_list(a, false)
                ==> may_be(w, r, at, among_text(q, written@, a, constant_in(left.0), s)),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(super) fn among(
    profile: &Profile,
    left: (Term, Type),
    values: Vec<(Term, Type)>,
    written: &str,
) -> Predicate {
    proof_decl! {
        let ghost given = values@;
        let ghost x = left.0;
    }
    let (left, lt) = left;
    let negated = begins(written, "!");
    let run_time = has_run_time_list(&values);
    let to = match first_sure(&values) {
        Some(ty) => beside(ty),
        None => lt,
    };
    let (left, left_ty) = if lt.is_loose() || (matches!(lt, Type::Str) && !matches!(to, Type::Str))
    {
        (converted(profile, left, lt, to), to)
    } else {
        (left, lt)
    };
    proof_decl! { let ghost y = left; }
    let mut of: Vec<Term> = Vec::with_capacity(values.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            forall|i: int| 0 <= i < given.len() ==> plainly((#[trigger] given[i]).0.formal()),
            of@.len() == iter.index(),
            lt == Type::Str ==> forall|i: int| 0 <= i < of@.len() && given[i].1 == Type::Str ==> #[trigger] of@[i] == given[i].0,
    ))]
    for (value, ty) in values {
        proof! { assert((value, ty) == given[iter.index() as int]); }
        of.push(if ty.is_loose() && matches!(lt, Type::Guid) {
            guid_member(profile, value, ty)
        } else if ty.is_loose() || ty.is_number() == lt.is_number() {
            value
        } else {
            converted(profile, value, ty, beside(lt))
        });
    }
    let missing = if negated { Truth::True } else { Truth::False };
    // A null is neither in a list with a null written in it, nor not in it. A
    // string is never null, and a list beside one has none left.
    let neither = !lt.is_loose() && has_null(&of);
    proof_decl! { let ghost listed = of@; }
    let test = Predicate::test(left, Op::Eq(None), of, missing);
    proof_decl! { let ghost first = test.formal(); }
    // A list made at run time has the elements of any type: each is read as the
    // tested value's type.
    let test = match read_as_of(left_ty) {
        Some(to) if run_time => test.converted(to),
        _ => test,
    };
    let test = if neither {
        test.both_missing(Truth::Unknown)
    } else {
        test
    };
    proof_decl! { let ghost third = test.formal(); }
    let test = test.written(written);
    proof_decl! { let ghost dressed = test.formal(); }
    let test = if lt.is_loose() {
        test.elements(Elements::Any)
    } else {
        test
    };
    let r = if negated { test.negated() } else { test };
    proof! {
        reveal_strlit("in");
        reveal_strlit("!");
        assert forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
            #![trigger asks(q, w, at), worth_any(w, x, at, a), worth_any(w, given[0].0, at, just(Value::Str(s)))]
            given.len() == 1 && (written@ == "in"@ || written@ == "!in"@) && q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, x, at, a)
                && worth_any(w, given[0].0, at, just(Value::Str(s)))
                && lt == Type::Str && given[0].1 == Type::Str
                && constant_in(given[0].0) == Some(Value::Str(s)) && no_list(a, false)
            implies may_be(w, r, at, among_text(q, written@, a, constant_in(x), s)) by {
            lemma_in_negated(written@, negated);
            assert(!run_time) by {
                if run_time {
                    let k = choose|k: int| 0 <= k < given.len() && loose((#[trigger] given[k]).1);
                    assert(k == 0);
                }
            }
            lemma_const_str(given[0].0, s);
            assert(!neither) by {
                assert(listed =~= seq![given[0].0]);
            }
            assert(listed =~= seq![given[0].0]);
            assert(y == x);
            assert(third == first);
            if written@ == "in"@ {
                assert(r.formal() == dressed);
                lemma_among_one(q, w, at, x, given[0].0, listed, first, dressed, r, a, s);
            } else {
                assert(put_in(dressed, "negated"@, formal::Json::Bool(true), r.formal()));
                lemma_among_not_one(q, w, at, x, given[0].0, listed, first, dressed, r, a, s);
            }
        }
    }
    r
}

/// A dynamic value of a list beside a guid is read as one, so that it matches in
/// any letter case. A list stays the list it is.
// unproved(pending #5243): part of [`among`].
#[verus_spec(r =>
    requires
        plainly(value.formal()),
)]
fn guid_member(profile: &Profile, value: Term, ty: Type) -> Term {
    if let Some((constant, None)) = value.as_constant() {
        return if matches!(constant.kind, Is::List(_)) {
            value
        } else {
            converted(profile, value, ty, Type::Guid)
        };
    }
    // A list's text begins with a bracket, and a text's with a quote.
    let is_list = Predicate::test(
        Term::call("to_json", vec![value.again()]),
        Op::Prefix(Case::Exact.into()),
        vec![Term::text("[")],
        Truth::False,
    );
    let one = converted(profile, value.again(), ty, Type::Guid);
    Term::choose(vec![(is_list, value)], Some(one))
}

/// The type of the first value that has one type.
#[verus_spec(r =>
    ensures
        match r {
            Some(t) => !loose(t) && exists|i: int| 0 <= i < values@.len() && (#[trigger] values@[i]).1 == t && forall|k: int| 0 <= k < i ==> loose((#[trigger] values@[k]).1),
            None => forall|k: int| 0 <= k < values@.len() ==> loose((#[trigger] values@[k]).1),
        },
)]
fn first_sure(values: &[(Term, Type)]) -> Option<Type> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|k: int| 0 <= k < i ==> loose((#[trigger] values@[k]).1),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if !values[i].1.is_loose() {
            return Some(values[i].1);
        }
        i += 1;
    }
    None
}

/// Whether a value of a list is one that is made at run time and may be a list
/// of any type: a dynamic value that the query does not write.
#[verus_spec(r =>
    ensures
        r ==> exists|i: int| 0 <= i < values@.len() && loose((#[trigger] values@[i]).1),
)]
pub(super) fn has_run_time_list(values: &[(Term, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if values[i].1.is_loose() && values[i].0.as_constant().is_none() {
            return true;
        }
        i += 1;
    }
    false
}

/// What the elements of a list made at run time are read as, beside a value of
/// a type: a text's are texts. A number's, a `bool`'s and a time's are not read
/// yet: a text that is none of them makes the test unknown where Kusto's
/// conversion gives null, which `!in` finds true.
// unproved(pending #5243): part of [`among`].
#[verus_verify]
pub(super) fn read_as_of(ty: Type) -> Option<As> {
    match ty {
        Type::Str => Some(As::Str),
        _ => None,
    }
}

/// A test that gives the same whatever is in the texts it reads. One that is
/// more than a column or a constant is still read, so that the module has it.
// unproved(pending #5243): a test that reads nothing does not stop where a box
// on its left does, so what it gives is said of a row only where no read stops.
#[verus_spec(r =>
    requires
        plainly(tested.0.formal()),
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).formal()),
)]
pub(super) fn settled(
    profile: &Profile,
    tested: (Term, Type),
    values: Vec<Term>,
    gives: bool,
) -> Predicate {
    let mut parts = Vec::new();
    read_anyway(profile, tested, gives, &mut parts);
    proof_decl! { let ghost all = values@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            forall|i: int| 0 <= i < all.len() ==> plainly((#[trigger] all[i]).formal()),
    ))]
    for value in values {
        proof! { assert(value == all[iter.index() as int]); }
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
// unproved(pending #5243): part of [`settled`].
#[verus_spec(
    requires
        plainly(of.0.formal()),
)]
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
#[verus_spec(r =>
    ensures
        forall|s: Text| #[trigger] one_text(values@, s) && is_ascii_chars(s) ==> r.formal() == MeansCase::Ascii.formal(),
)]
pub(super) fn folds(profile: &Profile, values: &[Term]) -> Choice<Case> {
    let mut ascii = true;
    let mut simple = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|s: Text| #[trigger] one_text(values@, s) && is_ascii_chars(s) ==> ascii,
        decreases values@.len() - i,
    ))]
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
// unproved(no-decision): it names the two letter cases that are open.
#[verus_verify]
fn either_case(profile: &Profile) -> Choice<Case> {
    let why = profile.unknown("letter-case");
    Choice::open(&why, Case::Ascii, Case::Simple)
}

/// Whether every character of these texts is of ASCII.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < texts@.len() ==> is_ascii_chars((#[trigger] texts@[i])@),
)]
fn all_ascii(texts: &[&str]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|k: int| 0 <= k < i ==> is_ascii_chars((#[trigger] texts@[k])@),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if !texts[i].is_ascii() {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether simple folding does for every character of these texts.
// unproved(vendor): which letters Kusto's lower case joins is its own.
#[verus_verify]
fn all_simple(texts: &[&str]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
        decreases texts@.len() - i,
    ))]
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

// unproved(vendor): which letters Kusto's lower case joins is its own.
// Trusted: claims nothing.
#[verus_verify(external_body)]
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

verus! {

// ------------------------------------------------------------------ what the code makes
/// Whether these are one value, written as this text.
pub(super) open spec fn one_text(values: Seq<Term>, s: Text) -> bool {
    values.len() == 1 && constant_in(values[0]) == Some(Value::Str(s))
}

/// What `s in ("…")` may give, of a tested text with the outcomes `a`, whose
/// constant is `lc`, and one text that the query writes: the meaning's `among`.
pub(super) open spec fn among_one(q: Asked, a: Comes, lc: Option<Value>, s: Text) -> May {
    among_text(q, "in"@, a, lc, s)
}

/// The same for `in` or `!in`.
pub(super) open spec fn among_text(
    q: Asked,
    written: Text,
    a: Comes,
    lc: Option<Value>,
    s: Text,
) -> May {
    among_of(
        q,
        written,
        a,
        Type::Str,
        lc,
        listed_members(seq![just(Value::Str(s))], seq![(Type::Str, true)]),
    )
}

/// A term of a text that the meaning reads is written as that text.
proof fn lemma_const_str(of: Term, s: Text)
    requires
        constant_in(of) == Some(Value::Str(s)),
    ensures
        get(of.formal(), "const"@) == Some(formal::Json::Str(s)),
        get(of.formal(), "type"@) is None,
{
    reveal(opentide_semantics::form::constant);
    let j = of.formal();
    assert(get(j, "const"@) is Some);
    let c = get(j, "const"@)->0;
    match c {
        formal::Json::Null => {},
        formal::Json::Bool(_) => {},
        formal::Json::Int(_) => {},
        formal::Json::Real(_) => {},
        formal::Json::Str(_) => {},
        formal::Json::List(_) => {},
        formal::Json::Object(_) => {},
    }
}

/// `any` of one outcome is it.
proof fn lemma_any_of_one(may: May, f: Fate<Said>)
    requires
        may(f),
    ensures
        any_of(seq![may])(f),
{
    let fates = seq![f];
    assert(drawn(seq![may], fates));
    reveal_with_fuel(each_of, 3);
    if let Ok(c) = f {
        assert(Seq::<Said>::empty().push(c) =~= seq![c]);
        lemma_any_one(c);
    }
    assert(joined_any(fates) == f);
}

/// One written text is a member of the set, and `in` of it is `==` with it.
proof fn lemma_among_member(q: Asked, a: Comes, lc: Option<Value>, s: Text, t: Fate<Said>)
    requires
        compared_to(q, "=="@, a, Type::Str, just(Value::Str(s)), Type::Str, Some(Value::Str(s)))(t),
    ensures
        among_one(q, a, lc, s)(t),
{
    reveal_strlit("in");
    let v = Value::Str(s);
    let m = Member { value: v, ty: Type::Str, written: true, tabled: false };
    let fates = seq![Ok::<Value, Stop>(v)];
    let kinds = seq![(Type::Str, true)];
    let members = listed_members(seq![just(v)], kinds);
    assert(just(v)(fates[0]));
    assert(fates.drop_last() =~= Seq::<Fate<Value>>::empty());
    assert(kinds.drop_last() =~= Seq::<(Type, bool)>::empty());
    assert(spread_all(fates, kinds, false) == Ok::<Seq<Member>, Stop>(seq![m])) by {
        reveal_with_fuel(spread_all, 3);
        assert(Seq::<Member>::empty().push(m) =~= seq![m]);
    }
    assert(members(Ok(seq![m])));
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)));
    assert(seq![m].map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)) =~= seq![
        equals_member(q, a, Type::Str, lc, m),
    ]);
    lemma_any_of_one(equals_member(q, a, Type::Str, lc, m), t);
    assert(equal(seq![m])(t));
    let boxed = set_box(q, "in"@, a, Type::Str, members);
    assert(among_of(q, "in"@, a, Type::Str, lc, members)(t));
}

/// `in` is not written negated and `!in` is.
proof fn lemma_in_negated(written: Text, negated: bool)
    requires
        negated == ("!"@.len() <= written.len() && written.take("!"@.len() as int) == "!"@),
        written == "in"@ || written == "!in"@,
    ensures
        negated == (written == "!in"@),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("!");
    assert("!"@.len() == 1);
    if written == "in"@ {
        assert(written[0] == 'i');
        if negated {
            assert(written.take(1)[0] == "!"@[0]);
        }
    } else {
        assert(written[0] == '!');
        assert(written.take(1) =~= "!"@);
    }
}

/// A comparison with `!=` is the negation of one with `==`, for two texts.
proof fn lemma_negated_compared(q: Asked, a: Comes, b: Comes, t: Fate<Said>)
    requires
        compared_values(q, "!="@, a, Type::Str, b, Type::Str)(t),
    ensures
        crate::told::exact::not_of(compared_values(q, "=="@, a, Type::Str, b, Type::Str))(t),
{
    reveal_strlit("==");
    reveal_strlit("!=");
    reveal_strlit("<>");
    let ne = |x: Value, y: Value| related_values(q, "!="@, one(x), one(y));
    let eqf = |x: Value, y: Value| related_values(q, "=="@, one(x), one(y));
    assert(both_of(a, b, ne)(t));
    let (fx, fy) = choose|x: Fate<Value>, y: Fate<Value>| #[trigger]
        pair(a, b, x, y) && match both(x, y) {
            Err(stop) => t == Err::<Said, Stop>(stop),
            Ok((u, v)) => ne(u, v)(t),
        };
    match both(fx, fy) {
        Err(stop) => {
            let g = Err::<Said, Stop>(stop);
            assert(both_of(a, b, eqf)(g));
            assert(compared_values(q, "=="@, a, Type::Str, b, Type::Str)(g));
            assert(crate::told::exact::turned(g) == t);
        },
        Ok((u, v)) => {
            let tx = t->Ok_0;
            let g = Ok::<Said, Stop>(opentide_semantics::truth::not(tx));
            assert(t == Ok::<Said, Stop>(tx));
            assert(eqf(u, v)(g));
            assert(both_of(a, b, eqf)(g));
            assert(compared_values(q, "=="@, a, Type::Str, b, Type::Str)(g));
            assert(crate::told::exact::turned(g) == t);
        },
    }
}

/// One written text is a member of the set, and `!in` of it is `!=` with it.
proof fn lemma_among_not_member(q: Asked, a: Comes, lc: Option<Value>, s: Text, t: Fate<Said>)
    requires
        compared_values(q, "!="@, a, Type::Str, just(Value::Str(s)), Type::Str)(t),
    ensures
        among_text(q, "!in"@, a, lc, s)(t),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("in~");
    reveal_strlit("!in~");
    lemma_negated_compared(q, a, just(Value::Str(s)), t);
    let g = choose|g: Fate<Said>| #[trigger]
        compared_values(q, "=="@, a, Type::Str, just(Value::Str(s)), Type::Str)(g) && t
            == crate::told::exact::turned(g);
    assert(compared_to(q, "=="@, a, Type::Str, just(Value::Str(s)), Type::Str, Some(Value::Str(s)))(
        g,
    ));
    let v = Value::Str(s);
    let m = Member { value: v, ty: Type::Str, written: true, tabled: false };
    let fates = seq![Ok::<Value, Stop>(v)];
    let kinds = seq![(Type::Str, true)];
    let members = listed_members(seq![just(v)], kinds);
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)));
    assert(just(v)(fates[0]));
    assert(fates.drop_last() =~= Seq::<Fate<Value>>::empty());
    assert(kinds.drop_last() =~= Seq::<(Type, bool)>::empty());
    assert(spread_all(fates, kinds, false) == Ok::<Seq<Member>, Stop>(seq![m])) by {
        reveal_with_fuel(spread_all, 3);
        assert(Seq::<Member>::empty().push(m) =~= seq![m]);
    }
    assert(members(Ok(seq![m])));
    assert(seq![m].map_values(|m: Member| equals_member(q, a, Type::Str, lc, m)) =~= seq![
        equals_member(q, a, Type::Str, lc, m),
    ]);
    lemma_any_of_one(equals_member(q, a, Type::Str, lc, m), g);
    assert(equal(seq![m])(g));
    assert(of_members(members, equal)(g));
    assert(among_text(q, "!in"@, a, lc, s)(t));
}

/// The test that `s !in ("…")` is comes to what the meaning says.
proof fn lemma_among_not_one(
    q: Asked,
    w: World,
    at: Scope,
    x: Term,
    needle: Term,
    listed: Seq<Term>,
    first: formal::Json,
    dressed: formal::Json,
    r: Predicate,
    a: Comes,
    s: Text,
)
    requires
        asks(q, w, at),
        worth_any(w, x, at, a),
        worth_any(w, needle, at, just(Value::Str(s))),
        constant_in(needle) == Some(Value::Str(s)),
        get(needle.formal(), "const"@) == Some(formal::Json::Str(s)),
        no_list(a, false),
        listed =~= seq![needle],
        compares(first, x.formal(), Op::Eq(None), each(listed), Truth::True.formal()),
        crate::made::dressed(dressed, first),
        put_in(dressed, "negated"@, formal::Json::Bool(true), r.formal()),
    ensures
        may_be(w, r, at, among_text(q, "!in"@, a, constant_in(x), s)),
{
    reveal_strlit("!=");
    let b = just(Value::Str(s));
    let how = means::Op::Eq;
    let shaped = shape(how, Truth::True, Truth::True, false, true);
    lemma_sides(
        w,
        r,
        x,
        needle,
        first,
        first,
        first,
        dressed,
        Op::Eq(None),
        how,
        Truth::True,
        Truth::True,
        false,
        true,
        at,
        a,
        b,
    );
    assert(equality("!="@) && unequal("!="@));
    assert(said_of2(q, "!="@, a, Type::Str, b, Type::Str, x, needle)) by {
        reveal_with_fuel(one, 3);
        assert(no_list(b, false));
        assert(!may_miss(b));
    }
    lemma_close_sides(
        q,
        "!="@,
        a,
        Type::Str,
        b,
        Type::Str,
        a,
        b,
        shaped,
        how,
        Truth::True,
        Truth::True,
        false,
        true,
        x,
        needle,
        (constant_text(needle) is Some),
    );
    assert forall|t: Fate<Said>| #[trigger]
        tried(w.env, w.module.tokenizers, shaped, a, seq![b])(t) implies among_text(
        q,
        "!in"@,
        a,
        constant_in(x),
        s,
    )(t) by {
        assert(compared_sides(
            q,
            "!="@,
            a,
            Type::Str,
            constant_in(x),
            b,
            Type::Str,
            Some(Value::Str(s)),
        )(t));
        assert(compared_values(q, "!="@, a, Type::Str, b, Type::Str)(t));
        lemma_among_not_member(q, a, constant_in(x), s, t);
    }
    lemma_wider_may_be(
        w,
        r,
        at,
        tried(w.env, w.module.tokenizers, shaped, a, seq![b]),
        among_text(q, "!in"@, a, constant_in(x), s),
    );
}

/// The test that `s in ("…")` is comes to what the meaning says.
proof fn lemma_among_one(
    q: Asked,
    w: World,
    at: Scope,
    x: Term,
    needle: Term,
    listed: Seq<Term>,
    first: formal::Json,
    dressed: formal::Json,
    r: Predicate,
    a: Comes,
    s: Text,
)
    requires
        q.rows == q.rows,
        asks(q, w, at),
        worth_any(w, x, at, a),
        worth_any(w, needle, at, just(Value::Str(s))),
        constant_in(needle) == Some(Value::Str(s)),
        get(needle.formal(), "const"@) == Some(formal::Json::Str(s)),
        no_list(a, false),
        listed =~= seq![needle],
        compares(first, x.formal(), Op::Eq(None), each(listed), Truth::False.formal()),
        crate::made::dressed(dressed, first),
        r.formal() == dressed,
    ensures
        may_be(w, r, at, among_one(q, a, constant_in(x), s)),
{
    reveal_strlit("==");
    let b = just(Value::Str(s));
    let how = means::Op::Eq;
    let shaped = shape(how, Truth::False, Truth::False, false, false);
    lemma_sides(
        w,
        r,
        x,
        needle,
        first,
        first,
        first,
        dressed,
        Op::Eq(None),
        how,
        Truth::False,
        Truth::False,
        false,
        false,
        at,
        a,
        b,
    );
    assert(equality("=="@) && !unequal("=="@));
    assert(said_of2(q, "=="@, a, Type::Str, b, Type::Str, x, needle)) by {
        reveal_with_fuel(one, 3);
        assert(no_list(b, false));
        assert(!may_miss(b));
    }
    lemma_close_sides(
        q,
        "=="@,
        a,
        Type::Str,
        b,
        Type::Str,
        a,
        b,
        shaped,
        how,
        Truth::False,
        Truth::False,
        false,
        false,
        x,
        needle,
        (constant_text(needle) is Some),
    );
    assert forall|t: Fate<Said>| #[trigger]
        tried(w.env, w.module.tokenizers, shaped, a, seq![b])(t) implies among_one(
        q,
        a,
        constant_in(x),
        s,
    )(t) by {
        reveal_strlit("==");
        assert(compared_sides(
            q,
            "=="@,
            a,
            Type::Str,
            constant_in(x),
            b,
            Type::Str,
            Some(Value::Str(s)),
        )(t));
        assert(compared_to(q, "=="@, a, Type::Str, b, Type::Str, Some(Value::Str(s)))(t));
        lemma_among_member(q, a, constant_in(x), s, t);
    }
    lemma_wider_may_be(
        w,
        r,
        at,
        tried(w.env, w.module.tokenizers, shaped, a, seq![b]),
        among_one(q, a, constant_in(x), s),
    );
}

/// The two comparisons joined, and turned where asked.
proof fn lemma_within(
    w: World,
    at: Scope,
    low: Predicate,
    high: Predicate,
    all: Predicate,
    inner: Predicate,
    r: Predicate,
    negated: bool,
    first: May,
    second: May,
)
    requires
        may_be(w, low, at, first),
        may_be(w, high, at, second),
        forall|p: means::Predicate| #[trigger]
            says(all.formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(seq![low, high], ps)),
        negated ==> forall|p: means::Predicate| #[trigger]
            says(inner.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                all.formal(),
                *q,
            )),
        !negated ==> inner == all,
        crate::made::dressed(r.formal(), inner.formal()),
    ensures
        may_be(
            w,
            r,
            at,
            if negated {
                not_of(all_of(seq![first, second]))
            } else {
                all_of(seq![first, second])
            },
        ),
{
    let both = all_of(seq![first, second]);
    assert forall|p: means::Predicate| #[trigger] says(all.formal(), p) implies comes_to(
        w,
        p,
        at,
        both,
    ) by {
        let ps = p->All_0;
        assert(says(seq![low, high][0].formal(), ps[0]));
        assert(says(seq![low, high][1].formal(), ps[1]));
        assert forall|i: int| 0 <= i < ps.len() implies comes_to(
            w,
            #[trigger] ps[i],
            at,
            seq![first, second][i],
        ) by {
            if i == 0 {
            } else {
                assert(i == 1);
            }
        }
        lemma_all_comes(w, ps, at, seq![first, second]);
    }
    if negated {
        assert forall|p: means::Predicate| #[trigger] says(inner.formal(), p) implies comes_to(
            w,
            p,
            at,
            not_of(both),
        ) by {
            lemma_not_comes(w, *p->Not_0, at, both);
        }
        lemma_dressed_may(w, r, inner, at, not_of(both));
    } else {
        lemma_dressed_may(w, r, inner, at, both);
    }
}

/// What [`compared`] gives: of two sides that come to these, the test comes to
/// what KQL's comparison does, where [`said_of2`] holds.
#[verifier::opaque]
pub(super) closed spec fn compared_says(
    rows: RowsSay,
    written: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes, r2: Predicate|
        #![trigger asks(q, w, at), worth_any(w, left.0, at, a), worth_any(w, right.0, at, b), turned(written, r, r2)]
        q.rows == rows && asks(q, w, at) && worth_any(w, left.0, at, a) && worth_any(
            w,
            right.0,
            at,
            b,
        ) && turned(written, r, r2) && said_of2(q, written, a, left.1, b, right.1, left.0, right.0)
            ==> may_be(
            w,
            r2,
            at,
            compared_sides(
                q,
                written,
                a,
                left.1,
                constant_in(left.0),
                b,
                right.1,
                constant_in(right.0),
            ),
        )
}

/// [`compared_says`] of one query.
proof fn lemma_compared(
    q: Asked,
    w: World,
    at: Scope,
    written: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Predicate,
    r2: Predicate,
    a: Comes,
    b: Comes,
)
    requires
        compared_says(q.rows, written, left, right, r),
        asks(q, w, at),
        worth_any(w, left.0, at, a),
        worth_any(w, right.0, at, b),
        turned(written, r, r2),
        said_of2(q, written, a, left.1, b, right.1, left.0, right.0),
    ensures
        may_be(
            w,
            r2,
            at,
            compared_sides(
                q,
                written,
                a,
                left.1,
                constant_in(left.0),
                b,
                right.1,
                constant_in(right.0),
            ),
        ),
{
    reveal(compared_says);
}

/// What KQL says of `between`, where no span ends the range.
pub(super) open spec fn between_may(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    ca: Option<Value>,
    lo: Comes,
    tlo: Type,
    clo: Option<Value>,
    hi: Comes,
    thi: Type,
    chi: Option<Value>,
) -> May {
    let within = all_of(
        seq![
            compared_sides(q, ">="@, a, ta, ca, lo, tlo, clo),
            compared_sides(q, "<="@, a, ta, ca, hi, thi, chi),
        ],
    );
    if written == "!between"@ {
        not_of(within)
    } else {
        within
    }
}

/// The comparison that a written operator is.
pub(super) open spec fn relation_of(written: Text) -> Option<Relation> {
    if written == "=="@ {
        Some(Relation::Equal)
    } else if written == "!="@ || written == "<>"@ {
        Some(Relation::Unequal)
    } else if written == "<"@ {
        Some(Relation::Less)
    } else if written == "<="@ {
        Some(Relation::AtMost)
    } else if written == ">"@ {
        Some(Relation::More)
    } else if written == ">="@ {
        Some(Relation::AtLeast)
    } else {
        None
    }
}

/// Whether a written operator is `!=`.
pub(super) open spec fn unequal(written: Text) -> bool {
    written == "!="@ || written == "<>"@
}

/// The test made of a comparison, negated for `!=`.
pub(super) open spec fn turned(written: Text, r: Predicate, r2: Predicate) -> bool {
    if unequal(written) {
        put_in(r.formal(), "negated"@, formal::Json::Bool(true), r2.formal())
    } else {
        r2 == r
    }
}

/// Whether a module's operator is the one that a written operator compares by.
pub(super) open spec fn op_of(op: Op, written: Text) -> bool {
    match op {
        Op::Eq(None) => equality(written),
        Op::Lt => written == "<"@,
        Op::Le => written == "<="@,
        Op::Gt => written == ">"@,
        Op::Ge => written == ">="@,
        _ => false,
    }
}

/// What a module's operator is read as.
spec fn means_op(op: Op) -> means::Op {
    match op {
        Op::Eq(_) => means::Op::Eq,
        Op::Lt => means::Op::Lt,
        Op::Le => means::Op::Le,
        Op::Gt => means::Op::Gt,
        _ => means::Op::Ge,
    }
}

proof fn lemma_written_op(written: Text, how: Relation, op: Op)
    requires
        relation_of(written) == Some(how),
        match how {
            Relation::Equal | Relation::Unequal => op == Op::Eq(None),
            Relation::Less => op is Lt,
            Relation::AtMost => op is Le,
            Relation::More => op is Gt,
            Relation::AtLeast => op is Ge,
        },
    ensures
        op_of(op, written),
        unequal(written) <==> how is Unequal,
{
    reveal_strlit("==");
    reveal_strlit("!=");
    reveal_strlit("<>");
    reveal_strlit("<");
    reveal_strlit("<=");
    reveal_strlit(">");
    reveal_strlit(">=");
}

/// The operator of an equality asks for it, and that of an order does not.
proof fn lemma_eq_of_written(op: Op, written: Text)
    requires
        op_of(op, written),
    ensures
        equality(written) <==> op is Eq,
        op is Eq || order_op(written) == Some(
            match op {
                Op::Lt => means::Op::Lt,
                Op::Le => means::Op::Le,
                Op::Gt => means::Op::Gt,
                _ => means::Op::Ge,
            },
        ),
        unequal(written) ==> op is Eq,
{
    reveal_strlit("==");
    reveal_strlit("!=");
    reveal_strlit("<>");
    reveal_strlit("<");
    reveal_strlit("<=");
    reveal_strlit(">");
    reveal_strlit(">=");
}

/// The type a dynamic value is converted to beside one of a type.
pub(super) open spec fn beside_of(ty: Type) -> Type {
    match ty {
        Type::Int => Type::Long,
        Type::Guid => Type::Str,
        other => other,
    }
}

/// The type a text or a dynamic value at the right is read as.
pub(super) open spec fn read_beside_of(ty: Type) -> Type {
    if ty == Type::Guid {
        Type::Guid
    } else {
        beside_of(ty)
    }
}

/// What a conversion of `convert.rs` comes to.
pub(super) open spec fn conv(q: Asked, v: Comes, from: Type, to: Type, c: Option<Value>) -> Comes {
    as_written(value_converted(q, v, from, to), from, to, c)
}

/// Whether a term is written as a constant.
pub(super) open spec fn has_const(of: Term) -> bool {
    get(of.formal(), "const"@) is Some
}

/// A real number without its fraction.
pub(super) open spec fn cut(v: Value) -> Value {
    cast(v, Kind::Int, None, Fraction::Cut)
}

/// Whether a term writes a real number as its constant.
pub(super) open spec fn written_real(of: Term) -> bool {
    get(of.formal(), "const"@) matches Some(formal::Json::Real(_))
}

/// Whether a constant is a real with a whole number.
pub(super) open spec fn real_whole(c: Option<Value>) -> bool {
    c matches Some(v) && v is Real && cut(v) is Int
}

/// Whether a term is a real constant, which `one_as` writes as a text of its
/// own.
pub(super) open spec fn real_constant(of: Term, ty: Type) -> bool {
    (ty == Type::Real && has_const(of)) || constant_in(of) matches Some(Value::Real(_))
}

/// The type of the left side after a `bool` is counted.
pub(super) open spec fn counted_left(lt: Type, rt: Type) -> Type {
    if lt == Type::Bool && number_type(rt) {
        Type::Long
    } else {
        lt
    }
}

/// The same of the right side.
pub(super) open spec fn counted_right(lt: Type, rt: Type) -> Type {
    if rt == Type::Bool && number_type(lt) {
        Type::Long
    } else {
        rt
    }
}

/// What the left side of a comparison comes to in a module.
spec fn left_out(q: Asked, a: Comes, ta: Type, tb: Type, eq: bool, ca: Option<Value>) -> Comes {
    if loose(ta) && !loose(tb) {
        conv(q, a, ta, read_beside_of(tb), ca)
    } else if ta == Type::Bool && number_type(tb) && !(eq && tb == Type::Real) {
        conv(q, a, Type::Bool, Type::Long, ca)
    } else {
        a
    }
}

/// What the right side comes to in a module.
spec fn right_out(
    q: Asked,
    b: Comes,
    ta: Type,
    tb: Type,
    eq: bool,
    cb: Option<Value>,
    text: bool,
) -> Comes {
    if eq && tb == Type::Real && ta == Type::Bool {
        conv(q, b, Type::Real, Type::Bool, cb)
    } else if eq && tb == Type::Real && whole_type(ta) {
        conv(q, b, Type::Real, Type::Long, cb)
    } else if tb == Type::Bool && number_type(ta) {
        conv(q, b, Type::Bool, Type::Long, cb)
    } else if loose(tb) && !loose(ta) {
        conv(q, b, tb, read_beside_of(ta), cb)
    } else if loose(tb) || loose(ta) || ta == tb || (number_type(ta) && number_type(tb)) {
        b
    } else if ta == Type::Str {
        if !eq || (tb == Type::Guid && text) {
            b
        } else {
            conv(q, b, tb, Type::Str, cb)
        }
    } else if tb == Type::Str {
        conv(q, b, tb, read_beside_of(ta), cb)
    } else {
        b
    }
}

/// Whether a `==` of these is a test of texts, which says nothing of two
/// missing sides.
pub(super) open spec fn texts_test(ta: Type, tb: Type) -> bool {
    ta == Type::Str || (tb == Type::Str && loose(ta))
}

/// Whether no outcome is a list that a module tests element by element; `whole`
/// where it compares lists as they are, but for the empty one.
pub(super) open spec fn no_list(f: Comes, whole: bool) -> bool {
    forall|v: Value| #[trigger] f(Ok(v)) && one(v) is List ==> whole && one(v)->List_0.len() > 0
}

/// Whether an outcome may be missing.
pub(super) open spec fn may_miss(f: Comes) -> bool {
    exists|v: Value| #[trigger] f(Ok(v)) && one(v) is Missing
}

/// Whether a module's test of two values says what KQL does of these.
pub(super) open spec fn fits(x: Comes, y: Comes, ta: Type, tb: Type, eq: bool) -> bool {
    let whole = loose(ta) || loose(tb);
    &&& no_list(x, whole)
    &&& no_list(y, whole)
    &&& eq && texts_test(ta, tb) ==> !(may_miss(x) && may_miss(y))
}

/// The two sides that KQL compares.
pub(super) open spec fn brought_of(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
) -> Option<(Comes, Comes)> {
    super::meaning::values::brought(q, equality(written), a, ta, b, tb)
}

/// Whether one side is a time or a timespan and the other a number.
pub(super) open spec fn counts_ticks(ta: Type, tb: Type) -> bool {
    ||| (ta == Type::Time || ta == Type::Span) && number_type(tb)
    ||| (tb == Type::Time || tb == Type::Span) && number_type(ta)
}

/// Where the two sides come from no conversion that KQL has, anything may be.
proof fn lemma_no_brought(q: Asked, written: Text, a: Comes, ta: Type, b: Comes, tb: Type)
    ensures
        brought_of(q, written, a, ta, b, tb) == super::meaning::values::brought(
            q,
            equality(written),
            a,
            ta,
            b,
            tb,
        ),
{
}

proof fn lemma_anything(
    w: World,
    r: Predicate,
    at: Scope,
    may: crate::told::exact::May,
    written: Text,
    q: Asked,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    ca: Option<Value>,
    cb: Option<Value>,
)
    requires
        brought_of(q, written, a, ta, b, tb) is None,
        may == compared_sides(q, written, a, ta, ca, b, tb, cb),
    ensures
        may_be(w, r, at, may),
{
    assert forall|t: Fate<Said>| #[trigger] may(t) by {
        assert(compared_values(q, written, a, ta, b, tb)(t));
        lemma_sides_contains(q, written, a, ta, ca, b, tb, cb, t);
    }
    assert forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) implies crate::told::exact::comes_to(w, p, at, may) by {
        reveal(crate::told::exact::comes_to);
    }
}

/// Where KQL says anything of a span beside a time, what is made of it is no
/// matter.
proof fn lemma_spans_none(q: Asked, written: Text, a: Comes, ta: Type, b: Comes, tb: Type)
    requires
        brought_of(q, written, a, ta, b, tb) is Some,
    ensures
        !(ta == Type::Span && tb == Type::Time),
        !(ta == Type::Time && tb == Type::Span),
{
}

/// Saying how an operator is written keeps every other key.
proof fn lemma_dressed_keys(r: formal::Json, of: formal::Json) {
}

/// The test that a comparison is.
spec fn shape(
    how: means::Op,
    missing: Truth,
    both: Truth,
    whole: bool,
    negated: bool,
) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op: how,
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(MeansCase::Exact),
        convert: None,
        elements: means::Choice::Set(
            if whole {
                Elements::Whole
            } else {
                Elements::Any
            },
        ),
        negated: means::Choice::Set(negated),
        missing: means::Choice::Set(missing),
        both_missing: means::Choice::Set(both),
    }
}

/// The test made of a comparison is read as its shape.
proof fn lemma_sides(
    w: World,
    r: Predicate,
    x: Term,
    y: Term,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    dressed_as: formal::Json,
    op: Op,
    how: means::Op,
    missing: Truth,
    both: Truth,
    whole: bool,
    negated: bool,
    at: Scope,
    a: Comes,
    b: Comes,
)
    requires
        compares(first, x.formal(), op, each(seq![y]), missing.formal()),
        how == means_op(op),
        op is Eq ==> op == Op::Eq(None),
        op is Eq || op is Lt || op is Le || op is Gt || op is Ge,
        if both == missing {
            second == first
        } else {
            put_in(first, "both_missing"@, both.formal(), second)
        },
        if whole {
            put_in(second, "elements"@, Elements::Whole.formal(), third)
        } else {
            third == second
        },
        crate::made::dressed(dressed_as, third),
        if negated {
            put_in(dressed_as, "negated"@, formal::Json::Bool(true), r.formal())
        } else {
            r.formal() == dressed_as
        },
        worth_any(w, x, at, a),
        worth_any(w, y, at, b),
    ensures
        may_be(
            w,
            r,
            at,
            tried(
                w.env,
                w.module.tokenizers,
                shape(how, missing, both, whole, negated),
                a,
                seq![b],
            ),
        ),
{
    let shaped = shape(how, missing, both, whole, negated);
    assert forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) implies crate::told::outcomes::drafts::reads_test(
        p,
        x,
        seq![y],
        shaped,
    ) by {
        reveal_strlit("match");
        reveal_strlit("as");
        reveal_strlit("elements");
        reveal_strlit("negated");
        reveal_strlit("both_missing");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        reveal_strlit("from");
        let j = r.formal();
        lemma_plain_options(first, x.formal(), op, each(seq![y]), missing.formal());
        assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
            first,
            k,
        ) by {
            assert(get(j, k) == get(dressed_as, k));
            assert(get(dressed_as, k) == get(third, k));
            assert(get(third, k) == get(second, k));
        }
        assert(get(j, "match"@) == get(third, "match"@));
        assert(get(j, "as"@) == get(third, "as"@));
        assert(get(j, "elements"@) == get(third, "elements"@));
        assert(get(j, "both_missing"@) == get(third, "both_missing"@));
        lemma_test(first, j, x.formal(), op, each(seq![y]), missing.formal(), p);
        missing.lemma_reads();
        both.lemma_reads();
        Elements::Whole.lemma_reads();
        lemma_yes();
        let t = p->Test_0;
        let written = each(seq![y])->List_0;
        assert(written[0] == y.formal());
        assert(says_term(seq![y][0].formal(), t.values[0]));
        assert(t.op == how);
        assert(t.case == means::Choice::Set(MeansCase::Exact));
    }
    lemma_test_may_be(w, r, x, seq![y], shaped, at, a, seq![b]);
}

/// What the test of one value against one other gives.
proof fn lemma_value(
    q: Asked,
    written: Text,
    shaped: means::Test,
    how: means::Op,
    missing: Truth,
    both: Truth,
    whole: bool,
    negated: bool,
    u: Value,
    v: Value,
)
    requires
        equality(written) <==> how is Eq,
        equality(written) || order_op(written) == Some(how),
        how is Eq || how is Lt || how is Le || how is Gt || how is Ge,
        negated == unequal(written),
        missing == (if unequal(written) {
            Truth::True
        } else if equality(written) {
            Truth::False
        } else {
            Truth::Unknown
        }),
        equality(written) ==> (both is Unknown || (both == missing && !(one(u) is Missing && one(
            v,
        ) is Missing))),
        !equality(written) ==> both is Unknown,
        shaped == shape(how, missing, both, whole, negated),
        one(u) is List ==> whole && one(u)->List_0.len() > 0,
        one(v) is List ==> whole && one(v)->List_0.len() > 0,
    ensures
        related_values(q, written, one(u), one(v))(Ok(test(q.env, q.own, shaped, u, seq![v]))),
{
    reveal(test);
    let against = compared_with(
        seq![v],
        if whole {
            Elements::Whole
        } else {
            Elements::Any
        },
    );
    if whole {
        assert(against =~= seq![one(v)]);
    } else {
        lemma_compared_alone(v);
        assert(against =~= seq![one(v)]);
    }
    let t = one(u);
    let each = against.map_values(|v: Value| compare(q.env, q.own, shaped, t, v));
    let c = compare(q.env, q.own, shaped, t, one(v));
    assert(each =~= seq![c]);
    reveal_with_fuel(one, 3);
    lemma_one_again(u);
    lemma_one_again(v);
    lemma_any_one(c);
    assert(compare(q.env, q.own, crate::told::plain(how, MeansCase::Exact), t, one(v)) == c);
    assert((exists|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing) <==> one(
        v,
    ) is Missing) by {
        assert(against[0] == one(v));
    }
}

/// `true` is read as itself.
proof fn lemma_yes()
    ensures
        opentide_semantics::form::option::<bool>(formal::Json::Bool(true)) == Some(
            means::Choice::Set(true),
        ),
{
    let j = formal::Json::Bool(true);
    assert(true.word() == formal::value_of(j));
    assert(!opentide_semantics::canonical::has_key(j, "open"@));
    assert(opentide_semantics::form::word_of::<bool>(j) == Some(true));
}

proof fn lemma_one_again(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_again(items[0]);
        }
    }
}

proof fn lemma_any_one(c: Said)
    ensures
        opentide_semantics::truth::any(seq![c]) == c,
{
    let s = seq![c];
    assert(s[0] == c);
    assert(s.drop_last() =~= Seq::<Said>::empty());
    assert(s.drop_first() =~= Seq::<Said>::empty());
}

/// What a constant at the left is read as while translating, and its type.
pub(super) open spec fn left_read(written: Text, ta: Type, tb: Type, ca: Option<Value>) -> Option<
    (Type, Value),
> {
    match (ca, left_as(equality(written), ta, tb)) {
        (Some(v), Some(to)) => match read_side(ta, to, v) {
            Some(w) => Some((to, w)),
            None => None,
        },
        _ => None,
    }
}

/// The type that a constant at the right is read as while translating.
pub(super) open spec fn right_to(written: Text, ta: Type, tb: Type) -> Type {
    if !equality(written) && !loose(tb) {
        Type::Long
    } else {
        met(ta)
    }
}

/// What a constant at the right is read as while translating: for `==` and
/// `!=` as the left's type, for `<` and its like where a loose value or a
/// `bool` is converted.
pub(super) open spec fn right_read(written: Text, ta: Type, tb: Type, cb: Option<Value>) -> Option<
    Value,
> {
    match cb {
        Some(v) => if !equality(written) {
            if (!loose(ta) && loose(tb)) || (number_type(ta) && tb == Type::Bool) {
                read_side(tb, right_to(written, ta, tb), v)
            } else {
                None
            }
        } else if !(ta == Type::Bool && whole_type(tb)) && !loose(ta) && ta != tb {
            read_constant(tb, met(ta), v)
        } else {
            None
        },
        None => None,
    }
}

/// Where a comparison is said of, once the constants that either side reads are
/// told by [`compared_sides`]. It leaves out where the code is known to differ:
/// `==` of a time or a timespan with a number; a constant that has a type that
/// its value does not; a list; and two missing sides of a test of texts.
pub(super) open spec fn said_of2(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    left: Term,
    right: Term,
) -> bool {
    let eq = equality(written);
    let ca = constant_in(left);
    let cb = constant_in(right);
    &&& !(eq && counts_ticks(ta, tb))
    &&& tb == Type::Bool && number_type(ta) ==> !(cb matches Some(Value::Real(_)))
    &&& eq && ta == Type::Str && !loose(tb) && tb != Type::Str && !(tb == Type::Guid && (
    constant_text(right) is Some)) ==> !real_constant(right, tb)
    &&& eq && ta == Type::Str && tb == Type::Guid && (constant_text(right) is Some) ==> !may_miss(b)
    &&& brought_of(q, written, a, ta, b, tb) matches Some((x, y)) ==> fits(x, y, ta, tb, eq)
    &&& left_read(written, ta, tb, ca) matches Some((to, w)) ==> fits(just(w), b, ta, tb, eq)
    &&& right_read(written, ta, tb, cb) matches Some(v) ==> fits(a, just(v), ta, tb, eq)
}

/// A comparison KQL makes is said by [`compared_sides`] too.
proof fn lemma_sides_contains(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    ca: Option<Value>,
    b: Comes,
    tb: Type,
    cb: Option<Value>,
    t: Fate<Said>,
)
    requires
        compared_values(q, written, a, ta, b, tb)(t),
    ensures
        compared_sides(q, written, a, ta, ca, b, tb, cb)(t),
{
    if equality(written) {
        if !(ta == Type::Bool && whole_type(tb)) {
            assert(compared_to(q, written, a, ta, b, tb, cb)(t));
        }
    }
}

/// What a constant read as `to` is, as the pair `(just(w), b)` that the sides
/// of a comparison are brought to.
proof fn lemma_left_sides(
    q: Asked,
    eq: bool,
    ta: Type,
    tb: Type,
    to: Type,
    w: Value,
    a: Comes,
    b: Comes,
)
    requires
        left_as(eq, ta, tb) == Some(to),
        !(eq && counts_ticks(ta, tb)),
    ensures
        super::meaning::values::brought(q, eq, a, ta, b, tb) matches Some((_, y)) && y == b,
        super::meaning::values::brought(q, eq, just(w), to, b, tb) == Some((just(w), b)),
{
}

/// What a constant read as a type is, beside the left side.
proof fn lemma_right_sides(
    q: Asked,
    eq: bool,
    ta: Type,
    tb: Type,
    to: Type,
    v: Value,
    a: Comes,
    b: Comes,
)
    requires
        !loose(ta),
        to == (if !eq && !loose(tb) {
            Type::Long
        } else {
            met(ta)
        }),
        (!eq && ((!loose(ta) && loose(tb)) || (number_type(ta) && tb == Type::Bool))) || (eq && !(ta
            == Type::Bool && whole_type(tb)) && ta != tb),
    ensures
        super::meaning::values::brought(q, eq, a, ta, just(v), to) == Some((a, just(v))),
{
}

/// A constant read as a type beside a typed left side is compared as it is.
proof fn lemma_holds_right(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    to: Type,
    v: Value,
    t: Fate<Said>,
)
    requires
        !loose(ta),
        super::meaning::values::brought(q, equality(written), a, ta, just(v), to) == Some(
            (a, just(v)),
        ),
        both_of(a, just(v), |u: Value, v: Value| related_values(q, written, one(u), one(v)))(t),
    ensures
        compared_values(q, written, a, ta, just(v), to)(t),
{
}

/// A constant read as another type is read so by [`read_side`] too.
proof fn lemma_read_side(from: Type, to: Type, v: Value, w: Value)
    requires
        read_constant(from, to, v) == Some(w),
    ensures
        read_side(from, to, v) == Some(w),
{
}

/// What the test reads of the left side is what KQL compares, or the constant
/// as it is read while translating.
#[verifier::spinoff_prover]
proof fn lemma_covered_left2(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    ca: Option<Value>,
    fa: Fate<Value>,
)
    requires
        !(equality(written) && counts_ticks(ta, tb)),
        brought_of(q, written, a, ta, b, tb) is Some,
        left_out(q, a, ta, tb, equality(written), ca)(fa),
    ensures
        ({
            let (x, _) = brought_of(q, written, a, ta, b, tb)->0;
            x(fa) || (left_read(written, ta, tb, ca) matches Some((to, w)) && fa == Ok::<
                Value,
                Stop,
            >(w))
        }),
{
    hide(value_converted);
    hide(read_constant);
    if loose(ta) && !loose(tb) {
        assert(read_beside_of(tb) == met(tb));
        lemma_conv(q, a, ta, met(tb), ca, fa);
        if let Some(k) = ca {
            if let Some(w) = read_constant(ta, met(tb), k) {
                lemma_read_side(ta, met(tb), k, w);
            }
        }
    } else if ta == Type::Bool && number_type(tb) && !(equality(written) && tb == Type::Real) {
        lemma_conv(q, a, Type::Bool, Type::Long, ca, fa);
        if let Some(k) = ca {
            if let Some(w) = read_constant(Type::Bool, Type::Long, k) {
                lemma_read_side(Type::Bool, Type::Long, k, w);
            }
        }
    }
}

/// What it reads of the right side is what KQL compares, or the constant as it
/// is read while translating.
#[verifier::spinoff_prover]
proof fn lemma_covered_right2(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    cb: Option<Value>,
    text: bool,
    y0: Term,
    fb: Fate<Value>,
)
    requires
        cb == constant_in(y0),
        !(equality(written) && counts_ticks(ta, tb)),
        tb == Type::Bool && number_type(ta) ==> !(cb matches Some(Value::Real(_))),
        equality(written) && ta == Type::Str && tb == Type::Guid && text ==> !may_miss(b),
        brought_of(q, written, a, ta, b, tb) is Some,
        right_out(q, b, ta, tb, equality(written), cb, text)(fb),
    ensures
        ({
            let (_, y) = brought_of(q, written, a, ta, b, tb)->0;
            y(fb) || (right_read(written, ta, tb, cb) matches Some(v) && fb == Ok::<Value, Stop>(v))
        }),
{
    hide(value_converted);
    hide(read_constant);
    let eq = equality(written);
    let g = ({
        let (_, y) = brought_of(q, written, a, ta, b, tb)->0;
        y(fb) || (right_read(written, ta, tb, cb) matches Some(v) && fb == Ok::<Value, Stop>(v))
    });
    if eq && tb == Type::Real && ta == Type::Bool {
        lemma_conv(q, b, Type::Real, Type::Bool, cb, fb);
        assert(g);
    } else if eq && tb == Type::Real && whole_type(ta) {
        assert(met(ta) == Type::Long);
        lemma_conv(q, b, Type::Real, Type::Long, cb, fb);
        assert(g);
    } else if tb == Type::Bool && number_type(ta) {
        lemma_conv(q, b, Type::Bool, Type::Long, cb, fb);
        if let Some(c) = cb {
            if let Some(w) = read_constant(Type::Bool, Type::Long, c) {
                reveal(read_constant);
                assert(c is Missing && w == Value::Missing);
                assert(read_constant(Type::Bool, met(ta), c) == Some(w)) by {
                    assert(met(ta) == Type::Long || met(ta) == Type::Real);
                }
                lemma_read_side(Type::Bool, met(ta), c, w);
                lemma_read_side(Type::Bool, Type::Long, c, w);
            }
        }
        assert(g);
    } else if loose(tb) && !loose(ta) {
        assert(read_beside_of(ta) == met(ta));
        lemma_conv(q, b, tb, met(ta), cb, fb);
        if let Some(c) = cb {
            if let Some(w) = read_constant(tb, met(ta), c) {
                lemma_read_side(tb, met(ta), c, w);
            }
        }
        assert(g);
    } else if loose(tb) || loose(ta) || ta == tb || (number_type(ta) && number_type(tb)) {
        assert(g);
    } else if ta == Type::Str {
        if !eq {
        } else if tb == Type::Guid && text {
            if let Ok(v) = fb {
                assert(!(one(v) is Missing)) by {
                    assert(!may_miss(b));
                }
            }
            assert(value_converted(q, b, Type::Guid, Type::Str)(fb)) by {
                reveal(value_converted);
            }
        } else {
            lemma_conv(q, b, tb, Type::Str, cb, fb);
        }
        assert(g);
    } else if tb == Type::Str {
        assert(read_beside_of(ta) == met(ta));
        lemma_conv(q, b, tb, met(ta), cb, fb);
        assert(g);
    }
}

/// What the pair of outcomes that the test reads is among those KQL compares.
proof fn lemma_covered_sides(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    cb: Option<Value>,
    ca: Option<Value>,
    text: bool,
    x0: Term,
    y0: Term,
    fa: Fate<Value>,
    fb: Fate<Value>,
)
    requires
        ca == constant_in(x0),
        cb == constant_in(y0),
        text == (constant_text(y0) is Some),
        said_of2(q, written, a, ta, b, tb, x0, y0),
        brought_of(q, written, a, ta, b, tb) is Some,
        left_out(q, a, ta, tb, equality(written), ca)(fa),
        right_out(q, b, ta, tb, equality(written), cb, text)(fb),
    ensures
        ({
            let (x, y) = brought_of(q, written, a, ta, b, tb)->0;
            (x(fa) && y(fb)) || (left_read(written, ta, tb, ca) matches Some((to, w)) && fa == Ok::<
                Value,
                Stop,
            >(w) && b(fb)) || (right_read(written, ta, tb, cb) matches Some(v) && a(fa) && fb
                == Ok::<Value, Stop>(v))
        }),
{
    lemma_covered_left2(q, written, a, ta, b, tb, ca, fa);
    lemma_covered_right2(q, written, a, ta, b, tb, cb, text, y0, fb);
    let eq = equality(written);
    if left_read(written, ta, tb, ca) is Some {
        let (to, w) = left_read(written, ta, tb, ca)->0;
        assert(left_as(eq, ta, tb) == Some(to));
        lemma_left_sides(q, eq, ta, tb, to, w, a, b);
        assert(right_read(written, ta, tb, cb) is None);
    }
    if right_read(written, ta, tb, cb) is Some {
        assert(left_out(q, a, ta, tb, eq, ca) == a);
    }
}

/// What the test comes to is what KQL says of the two comparisons, the
/// constants that a side reads included.
proof fn lemma_close_sides(
    q: Asked,
    written: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    a4: Comes,
    b4: Comes,
    shaped: means::Test,
    how: means::Op,
    missing: Truth,
    both: Truth,
    whole: bool,
    negated: bool,
    x0: Term,
    y0: Term,
    text: bool,
)
    requires
        text == (constant_text(y0) is Some),
        equality(written) <==> how is Eq,
        equality(written) || order_op(written) == Some(how),
        how is Eq || how is Lt || how is Le || how is Gt || how is Ge,
        negated == unequal(written),
        missing == (if unequal(written) {
            Truth::True
        } else if equality(written) {
            Truth::False
        } else {
            Truth::Unknown
        }),
        both == (if equality(written) && !texts_test(ta, tb) {
            Truth::Unknown
        } else {
            missing
        }),
        whole == (loose(ta) || loose(tb)),
        shaped == shape(how, missing, both, whole, negated),
        said_of2(q, written, a, ta, b, tb, x0, y0),
        brought_of(q, written, a, ta, b, tb) is Some,
        a4 == left_out(q, a, ta, tb, equality(written), constant_in(x0)),
        b4 == right_out(q, b, ta, tb, equality(written), constant_in(y0), text),
    ensures
        forall|t: Fate<Said>| #[trigger]
            tried(q.env, q.own, shaped, a4, seq![b4])(t) ==> compared_sides(
                q,
                written,
                a,
                ta,
                constant_in(x0),
                b,
                tb,
                constant_in(y0),
            )(t),
{
    let eq = equality(written);
    let ca = constant_in(x0);
    let cb = constant_in(y0);
    let (x, y) = brought_of(q, written, a, ta, b, tb)->0;
    assert forall|t: Fate<Said>| #[trigger]
        tried(q.env, q.own, shaped, a4, seq![b4])(t) implies compared_sides(
        q,
        written,
        a,
        ta,
        ca,
        b,
        tb,
        cb,
    )(t) by {
        let (fa, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger a4(f), crate::told::outcomes::drawn(seq![b4], fates)]
            a4(f) && crate::told::outcomes::drawn(seq![b4], fates) && t
                == crate::told::outcomes::compared(
                q.env,
                q.own,
                shaped,
                f,
                crate::told::outcomes::in_order(fates),
            );
        let fb = fates[0];
        assert(seq![b4][0](fates[0]));
        lemma_one_drawn(fates);
        lemma_covered_sides(q, written, a, ta, b, tb, cb, ca, text, x0, y0, fa, fb);
        if x(fa) && y(fb) {
            lemma_holds(
                q,
                written,
                x,
                y,
                ta,
                tb,
                shaped,
                how,
                missing,
                both,
                whole,
                negated,
                fa,
                fb,
                t,
            );
            assert(compared_values(q, written, a, ta, b, tb)(t));
            lemma_sides_contains(q, written, a, ta, ca, b, tb, cb, t);
        } else if left_read(written, ta, tb, ca) is Some && fa == Ok::<Value, Stop>(
            (left_read(written, ta, tb, ca)->0).1,
        ) && b(fb) {
            let (to, w) = left_read(written, ta, tb, ca)->0;
            lemma_left_sides(q, eq, ta, tb, to, w, a, b);
            lemma_holds(
                q,
                written,
                just(w),
                b,
                ta,
                tb,
                shaped,
                how,
                missing,
                both,
                whole,
                negated,
                fa,
                fb,
                t,
            );
            assert(compared_values(q, written, just(w), to, b, tb)(t));
        } else {
            let v = right_read(written, ta, tb, cb)->0;
            assert(a(fa) && fb == Ok::<Value, Stop>(v));
            assert(just(v)(fb));
            lemma_right_sides(q, eq, ta, tb, right_to(written, ta, tb), v, a, b);
            lemma_holds(
                q,
                written,
                a,
                just(v),
                ta,
                tb,
                shaped,
                how,
                missing,
                both,
                whole,
                negated,
                fa,
                fb,
                t,
            );
            lemma_holds_right(q, written, a, ta, right_to(written, ta, tb), v, t);
        }
    }
}

proof fn lemma_one_drawn(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 1,
    ensures
        crate::told::outcomes::in_order(fates) == match fates[0] {
            Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
            Err(stop) => Err(stop),
        },
{
    reveal_with_fuel(each_of, 3);
    if let Ok(v) = fates[0] {
        assert(Seq::<Value>::empty().push(v) =~= seq![v]);
    }
}

/// What a conversion of `convert.rs` gives is the meaning's, or the constant as
/// read while translating.
#[verifier::spinoff_prover]
proof fn lemma_conv(q: Asked, v: Comes, from: Type, to: Type, c: Option<Value>, f: Fate<Value>)
    requires
        conv(q, v, from, to, c)(f),
    ensures
        value_converted(q, v, from, to)(f) || (c matches Some(k) && read_constant(
            from,
            to,
            k,
        ) matches Some(w) && f == Ok::<Value, Stop>(w)),
{
    hide(value_converted);
    hide(read_constant);
}

/// A pair of outcomes of the sides, compared by the test, is allowed.
proof fn lemma_holds(
    q: Asked,
    written: Text,
    x: Comes,
    y: Comes,
    ta: Type,
    tb: Type,
    shaped: means::Test,
    how: means::Op,
    missing: Truth,
    both: Truth,
    whole: bool,
    negated: bool,
    fa: Fate<Value>,
    fb: Fate<Value>,
    t: Fate<Said>,
)
    requires
        equality(written) <==> how is Eq,
        equality(written) || order_op(written) == Some(how),
        how is Eq || how is Lt || how is Le || how is Gt || how is Ge,
        negated == unequal(written),
        missing == (if unequal(written) {
            Truth::True
        } else if equality(written) {
            Truth::False
        } else {
            Truth::Unknown
        }),
        both == (if equality(written) && !texts_test(ta, tb) {
            Truth::Unknown
        } else {
            missing
        }),
        whole == (loose(ta) || loose(tb)),
        shaped == shape(how, missing, both, whole, negated),
        fits(x, y, ta, tb, equality(written)),
        x(fa),
        y(fb),
        t == crate::told::outcomes::compared(
            q.env,
            q.own,
            shaped,
            fa,
            match fb {
                Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
                Err(stop) => Err(stop),
            },
        ),
    ensures
        both_of(x, y, |u: Value, v: Value| related_values(q, written, one(u), one(v)))(t),
{
    let holds = |u: Value, v: Value| related_values(q, written, one(u), one(v));
    assert(pair(x, y, fa, fb));
    if let (Ok(u), Ok(v)) = (fa, fb) {
        assert(x(Ok(u)));
        assert(y(Ok(v)));
        if one(u) is Missing && one(v) is Missing && equality(written) && texts_test(ta, tb) {
            assert(may_miss(x) && may_miss(y));
        }
        lemma_value(q, written, shaped, how, missing, both, whole, negated, u, v);
        assert(holds(u, v)(t));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::folds_simply;
    use super::has_no_fraction;

    #[test]
    fn a_letter_that_shares_its_capital_does_not_fold_simply() {
        for (letter, simply) in [
            ('a', true),
            ('é', true),
            ('k', false),
            ('S', false),
            ('σ', false),
        ] {
            assert_eq!(folds_simply(letter), simply, "{letter}");
        }
    }

    #[test]
    fn a_real_has_no_fraction_only_where_it_is_whole() {
        assert!(has_no_fraction(638_396_640_000_000_000.0_f64.to_bits()));
        assert!(has_no_fraction((-5.0_f64).to_bits()));
        assert!(!has_no_fraction(10_000_000.5_f64.to_bits()));
        assert!(!has_no_fraction(f64::NAN.to_bits()));
        assert!(!has_no_fraction(f64::INFINITY.to_bits()));
    }
}
