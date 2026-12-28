//! What kind of number an expression is, and what Elasticsearch compares where a
//! number stands beside it: rounded to that kind, or with a factor moved over.

#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    Step, another_in_a_list, anywhere, as_double_of, as_float, bits_of, double_typed, float_in,
    half_up, indexed_as, is_zero_written, kind_of_parts, number_kind, one_step, past_whole,
    rounded_to, rounds_in_list, run_stays, solved, step_of, turned_by, whole_in, written_of,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    calc_of, literal_in, names_a_field, real_literal, same_number, too_long,
};
use crate::eql::value::{Literal, MINUS, java_double};
#[cfg(verus_keep_ghost)]
use crate::eql::value::{is_above_nought, lemma_finite};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, itself};
use crate::texts::number::{Number, double, finite, no_fraction, number};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use opentide_eql::reading::{Calc, Expr, Says, Sign};
use opentide_mir::{Operation, Value as Read, arithmetic, divide, round};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, nearest as nearest_double};
use opentide_semantics::words::{Half, Quotient};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled as units, two_to};
use std::cmp::Ordering;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

use super::planned::{numbers_in_order, real};
use super::shape::{calculation, is_minus_zero, literal_of, reads_a_field, written};
use super::{Lower, mirrored};

/// What kind of number an expression gives.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Whole,
    Float,
    Double,
    /// The mapping of a field would say.
    Unknown,
}

/// What Elasticsearch compares instead, where it takes a factor over.
#[verus_verify]
pub(super) enum Over<'e> {
    /// An expression, in an order to a literal.
    Compared(&'e Expr, Sign, Literal),
    /// What this lowering does not say.
    Unsaid,
}

verus! {

impl Kind {
    /// The kind as the meaning has it.
    pub(super) open(super) spec fn means(self) -> meaning::conditions::Kind {
        match self {
            Kind::Whole => meaning::conditions::Kind::Whole,
            Kind::Float => meaning::conditions::Kind::Float,
            Kind::Double => meaning::conditions::Kind::Double,
            Kind::Unknown => meaning::conditions::Kind::Unknown,
        }
    }
}

/// Whether a literal is a finite number where it is a double, as every one is that
/// is written or computed here.
pub(super) open(super) spec fn is_sound(of: Literal) -> bool {
    of matches Literal::Real(x, _) ==> x.is_finite_spec()
}

/// Whether it is a number written that is 1 or more.
pub(super) open(super) spec fn at_least_one(of: Expr) -> bool {
    match literal_in(of) {
        Some(Written::Int(n)) => n >= 1,
        Some(Written::Real(bits, _)) => 0x3ff0_0000_0000_0000u64 <= bits
            <= 0x7ff0_0000_0000_0000u64,
        _ => false,
    }
}

/// Whether a run multiplies two numbers of which one is 1 or more, which keeps the
/// other one apart from 0.
pub(super) open(super) spec fn keeps_apart(first: Expr, rest: Seq<(Calc, Expr)>) -> bool {
    rest.len() == 1 && (at_least_one(first) || at_least_one(rest[0].1))
}

/// Whether what a query writes comes to a number above 0 by its form: a number, a
/// sum, or a product of whole numbers or with a factor of 1 or more. Any other
/// product of doubles may be too small to be told from 0, so `whole` says that
/// only whole numbers may stand here.
pub(super) open(super) spec fn above_nought(of: Expr, whole: bool) -> bool
    decreases of,
    via above_nought_ends
{
    match of.says {
        Says::Math(first, rest) => {
            let whole = whole || has_product(rest@) && !keeps_apart(*first, rest@);
            &&& !too_long(rest@)
            &&& above_nought(*first, whole)
            &&& forall|i: int|
                0 <= i < rest@.len() ==> ((#[trigger] rest@[i]).0 is Add || rest@[i].0 is Multiply)
                    && above_nought(rest@[i].1, whole)
        },
        _ => literal_in(of) matches Some(w) && is_above_nought(w) && (whole ==> w is Int),
    }
}

#[via_fn]
proof fn above_nought_ends(of: Expr, whole: bool) {
    lemma_parts_smaller(of);
    if let Says::Math(first, rest) = of.says {
        assert(parts_of(of)[0] == *first);
        assert forall|i: int| 0 <= i < rest@.len() implies is_smaller_than(
            (#[trigger] rest@[i]).1,
            of,
        ) by {
            assert(parts_of(of)[i + 1] == rest@[i].1);
        }
    }
}

pub(super) open(super) spec fn has_product(rest: Seq<(Calc, Expr)>) -> bool {
    exists|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 is Multiply
}

/// An expression without the signs before it.
pub(super) open(super) spec fn unsigned_of(of: Expr) -> Expr
    decreases of,
{
    match of.says {
        Says::Signed { of: x, .. } => unsigned_of(*x),
        _ => of,
    }
}

/// Whether it is a comparison.
pub(super) open(super) spec fn is_comparison() -> spec_fn(Expr) -> bool {
    |x: Expr| x.says is Compare
}

/// Whether it is `and`, `or` or `not`.
pub(super) open(super) spec fn is_connective() -> spec_fn(Expr) -> bool {
    |x: Expr| x.says is And || x.says is Or || x.says is Not
}

/// What `taken_over` answers is what Elasticsearch does, `step`, with a comparison
/// by `sign` beside the whole number `n`.
pub(super) open(super) spec fn says_step(
    r: Option<Over>,
    step: Step,
    sign: Sign,
    n: Option<int>,
) -> bool {
    match r {
        None => step is Stays,
        Some(Over::Unsaid) => step is Asked,
        Some(Over::Compared(of, by, to)) => step matches Step::Moves(x, k, divides) && x == *of
            && by == turned_by(sign, k) && is_sound(to) && (n matches Some(n) && to.means()
            == written_of(solved(divides, opentide_semantics::value::Value::Int(n), k))),
    }
}

/// The whole number a literal is, where it is one.
pub(super) open(super) spec fn whole_of_literal(of: Option<&Literal>) -> Option<int> {
    match of {
        Some(Literal::Int(n)) => Some(*n as int),
        _ => None,
    }
}

} // verus!

/// The operator of a function that multiplies or divides.
#[verus_spec(r =>
    ensures
        r == match calc_of(name@) {
            Some(calc) if calc is Multiply || calc is Divide => Some(calc),
            _ => None,
        },
)]
pub(super) fn factor(name: &str) -> Option<Calc> {
    match calculation(name) {
        Some(calc) if matches!(calc, Calc::Multiply | Calc::Divide) => Some(calc),
        _ => None,
    }
}

/// The kind of what is computed from two numbers.
#[verus_spec(r => ensures r.means() == meaning::conditions::common(a.means(), b.means()))]
pub(super) fn common(a: Kind, b: Kind) -> Kind {
    if matches!(a, Kind::Double) || matches!(b, Kind::Double) {
        Kind::Double
    } else if matches!(a, Kind::Unknown) || matches!(b, Kind::Unknown) {
        Kind::Unknown
    } else if matches!(a, Kind::Float) || matches!(b, Kind::Float) {
        Kind::Float
    } else {
        Kind::Whole
    }
}

/// Whether an expression is the number 0.
#[verus_spec(r =>
    ensures
        r == (literal_in(*node) matches Some(w) && is_zero_written(w)),
)]
pub(super) fn is_zero(node: &Expr) -> bool {
    match literal_of(node) {
        Some(literal) => literal.is_zero(),
        None => false,
    }
}

/// Whether a number written is 1 or more.
#[verus_spec(r => ensures r == at_least_one(*node))]
fn is_at_least_one(node: &Expr) -> bool {
    match literal_of(node) {
        Some(Literal::Int(n)) => n >= 1,
        Some(Literal::Real(x, _)) => {
            let bits = x.to_bits();
            0x3ff0_0000_0000_0000 <= bits && bits <= 0x7ff0_0000_0000_0000
        }
        _ => false,
    }
}

/// Whether what a query writes comes to a number above 0 by its form
/// ([`lemma_above_nought`]), with `whole` by whole numbers alone.
#[verus_spec(r =>
    ensures
        r == above_nought(*node, whole),
    decreases node,
)]
pub(super) fn is_above_zero(node: &Expr, whole: bool) -> bool {
    let Says::Math(first, rest) = &node.says else {
        return match literal_of(node) {
            Some(literal) => {
                literal.is_above_zero() && (!whole || matches!(literal, Literal::Int(_)))
            }
            None => false,
        };
    };
    proof! {
        lemma_parts_smaller(*node);
        assert(parts_of(*node)[0] == **first);
    }
    if rest.len() >= 32 {
        return false;
    }
    let mut product = false;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= rest@.len(),
            product == has_product(rest@.take(n as int)),
        decreases rest@.len() - n,
    ))]
    while n < rest.len() {
        product = product || matches!(rest[n].0, Calc::Multiply);
        proof! { lemma_one_more_product(rest@, n as int); }
        n += 1;
    }
    proof! { assert(rest@.take(n as int) =~= rest@); }
    let apart = rest.len() == 1 && (is_at_least_one(first) || is_at_least_one(&rest[0].1));
    let all = whole || product && !apart;
    if !is_above_zero(first, all) {
        return false;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= rest@.len(),
            node.says == Says::Math(*first, *rest),
            all == (whole || has_product(rest@) && !keeps_apart(**first, rest@)),
            forall|i: int|
                0 <= i < n ==> ((#[trigger] rest@[i]).0 is Add || rest@[i].0 is Multiply)
                    && above_nought(rest@[i].1, all),
        decreases rest@.len() - n,
    ))]
    while n < rest.len() {
        proof! {
            lemma_parts_smaller(*node);
            assert(parts_of(*node)[n + 1] == rest@[n as int].1);
        }
        if !matches!(rest[n].0, Calc::Add | Calc::Multiply) || !is_above_zero(&rest[n].1, all) {
            return false;
        }
        n += 1;
    }
    true
}

verus! {

proof fn lemma_one_more_product(rest: Seq<(Calc, Expr)>, n: int)
    requires
        0 <= n < rest.len(),
    ensures
        has_product(rest.take(n + 1)) == (has_product(rest.take(n)) || rest[n].0 is Multiply),
{
    let (few, more) = (rest.take(n), rest.take(n + 1));
    if has_product(few) {
        let i = choose|i: int| 0 <= i < few.len() && (#[trigger] few[i]).0 is Multiply;
        assert(more[i] == few[i]);
    }
    if rest[n].0 is Multiply {
        assert(more[n] == rest[n]);
    }
    if has_product(more) {
        let i = choose|i: int| 0 <= i < more.len() && (#[trigger] more[i]).0 is Multiply;
        if i < n {
            assert(few[i] == more[i]);
        }
    }
}

} // verus!

/// Whether a literal is a number that is not whole.
#[verus_spec(r =>
    ensures
        r == (literal.means() matches Written::Real(bits, _)
            && units(bits) % (two_to(1074) as int) != 0),
)]
pub(super) fn is_fraction(literal: &Literal) -> bool {
    match literal {
        Literal::Real(x, _) => !no_fraction(x.to_bits()),
        _ => false,
    }
}

/// Whether a double is 2^53 or further from 0.
#[verus_spec(r => ensures r == past_whole(x.to_bits_spec()))]
fn is_past_whole(x: f64) -> bool {
    let bits = x.to_bits();
    proof! {
        assert(bits & !0x8000_0000_0000_0000u64 == bits % 0x8000_0000_0000_0000u64)
            by (bit_vector);
    }
    bits & !MINUS >= 0x4340_0000_0000_0000
}

/// A double as a literal.
#[verus_spec(r =>
    requires
        x.is_finite_spec(),
    ensures
        r.means() == real_literal(x.to_bits_spec()),
        r matches Literal::Real(y, _) && y == x,
)]
pub(super) fn real_of(x: f64) -> Literal {
    Literal::Real(x, java_double(x))
}

/// The nearest whole number, and the larger of two, as Java rounds. `None` past
/// every whole number of 64 bits.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => n == half_up(x.to_bits_spec()) && opentide_semantics::text::fits(
                half_up(x.to_bits_spec()),
            ),
            None => !opentide_semantics::text::fits(half_up(x.to_bits_spec())),
        },
)]
pub(super) fn rounded(x: f64) -> Option<i64> {
    let bits = x.to_bits();
    proof! {
        lemma_half_up(x.to_bits_spec());
        let of = opentide_semantics::value::Value::Real(bits);
        assert(opentide_semantics::number::number(of) == Some(of));
    }
    let to = round(&Read::Real(bits), Half::Up, 0);
    proof! {
        let (n, d) = opentide_semantics::number::fraction(
            opentide_semantics::value::Value::Real(bits),
        );
        assert(d * opentide_semantics::number::ten_to((-0int) as nat) as int == d);
        assert(to is Int <==> opentide_semantics::text::fits(half_up(bits)));
        assert(to matches Read::Int(n) ==> n == half_up(bits));
    }
    match to {
        Read::Int(n) => Some(n),
        _ => None,
    }
}

verus! {

proof fn lemma_two_to_above(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_above((n - 1) as nat);
    }
}

/// Rounding halves up to no digits after the point is `half_up`.
proof fn lemma_half_up(bits: u64)
    ensures
        opentide_semantics::number::rounded(
            units(bits),
            two_to(1074) as int,
            Half::Up,
        ) == half_up(bits),
        opentide_semantics::number::ten_to(0) == 1,
{
    let (n, d) = (units(bits), two_to(1074) as int);
    lemma_two_to_above(1074);
    let (low, rest) = (n / d, n % d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    assert(low * d == d * low) by (nonlinear_arith);
    let up: int = if 2 * rest >= d {
        1
    } else {
        0
    };
    let left = 2 * rest + d - up * (2 * d);
    assert(2 * n + d == (low + up) * (2 * d) + left) by (nonlinear_arith)
        requires
            n == d * low + rest,
            left == 2 * rest + d - up * (2 * d),
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(2 * n + d, 2 * d, low + up, left);
}

} // verus!

/// The nearest `float`, as a double.
// unproved(library): Verus says nothing of what a cast between floats gives
#[verus_verify(external_body)]
#[verus_spec(r => ensures r.to_bits_spec() == meaning::values::to_float(x.to_bits_spec()))]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the index rounds in the same way"
)]
pub(super) fn nearest(x: f64) -> f64 {
    f64::from(x as f32)
}

/// The `float` nearest to the number a text writes, as a double.
// unproved(library): Rust reads an `f32` as Java's `Float.parseFloat` does, rounding once
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(x) => float_in(text@) == Some(x.to_bits_spec()),
            None => float_in(text@) is None,
        },
)]
fn float_of_text(text: &str) -> Option<f64> {
    text.parse::<f32>().ok().map(f64::from)
}

/// A number beside a field of doubles, or in a list beside a computed `float`:
/// the nearest `float`, or past 2^53 the nearest double.
#[verus_spec(r =>
    requires
        is_sound(literal),
    ensures
        r.means() == as_float(literal.means()),
        is_sound(r),
)]
fn in_float(literal: Literal) -> Literal {
    let x = match &literal {
        Literal::Int(n) => real(*n),
        Literal::Real(x, _) => *x,
        _ => return literal,
    };
    let near = nearest(x);
    // No value is as large as one that is none of the type.
    proof! {
        if is_finite(near.to_bits_spec()) {
            lemma_finite(near);
        }
    }
    if finite(near.to_bits()) && (near.to_bits() != x.to_bits() || is_past_whole(x)) {
        real_of(near)
    } else {
        literal
    }
}

/// The same beside a `double`: one past 2^53 may be none of the doubles.
#[verus_spec(r =>
    requires
        is_sound(literal),
    ensures
        r.means() == as_double_of(literal.means()),
        is_sound(r),
)]
fn in_double(literal: Literal) -> Literal {
    let x = match &literal {
        Literal::Int(n) => real(*n),
        Literal::Real(x, _) => *x,
        _ => return literal,
    };
    if is_past_whole(x) {
        proof! {
            match literal {
                Literal::Int(n) => {
                    lemma_nearest_finite(n as int, 1);
                    lemma_finite(x);
                },
                _ => {},
            }
        }
        real_of(x)
    } else {
        literal
    }
}

/// A literal in a list, as the kind of number that is looked up there.
#[verus_spec(r =>
    requires
        is_sound(literal),
    ensures
        r.means() == rounded_to(kind.means(), literal.means()),
        is_sound(r),
)]
pub(super) fn converted(kind: Kind, literal: Literal) -> Literal {
    match kind {
        Kind::Whole => match literal {
            Literal::Real(x, _) => match rounded(x) {
                Some(n) => Literal::Int(n),
                None => literal,
            },
            _ => literal,
        },
        Kind::Float => in_float(literal),
        Kind::Double => in_double(literal),
        Kind::Unknown => literal,
    }
}

/// A literal as the index has it beside a field: a field of whole numbers has no
/// minus zero, and one of doubles reads a number and a text as its own type.
#[verus_spec(r =>
    requires
        is_sound(literal),
    ensures
        r.means() == indexed_as(kind.means(), literal.means()),
        is_sound(r),
)]
pub(super) fn as_indexed(kind: Kind, literal: Literal) -> Literal {
    let text = match &literal {
        Literal::Text(text) => Some(text.as_str()),
        _ => None,
    };
    match (kind, text) {
        (Kind::Whole, _) => match &literal {
            Literal::Real(x, _) => {
                let bits = x.to_bits();
                if bits == 0 || bits == MINUS {
                    Literal::Int(0)
                } else {
                    literal
                }
            }
            _ => literal,
        },
        (Kind::Float, Some(text)) => match (number(text), float_of_text(text)) {
            (Some(_), Some(x)) if finite(x.to_bits()) => {
                proof! { lemma_finite(x); }
                real_of(x)
            }
            _ => literal,
        },
        (Kind::Float, None) => in_float(literal),
        (Kind::Double, Some(text)) => match number(text) {
            Some(Number::Whole(n)) => {
                let x = real(n);
                if is_past_whole(x) {
                    proof! {
                        lemma_nearest_finite(n as int, 1);
                        lemma_finite(x);
                    }
                    real_of(x)
                } else {
                    literal
                }
            }
            _ => literal,
        },
        (Kind::Double, None) => in_double(literal),
        (Kind::Unknown, _) => literal,
    }
}

verus! {

/// What `nearest` gives is finite.
pub(super) proof fn lemma_nearest_finite(n: int, d: int)
    ensures
        nearest_double(n, d) matches Some(bits) ==> is_finite(bits),
{
    if let Some(bits) = nearest_double(n, d) {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
        let size = opentide_semantics::number::nearest_size(
            (if n < 0 {
                -n
            } else {
                n
            }) as nat,
            d as nat,
        );
        assert(size < 2047 * two_to(52));
        assert(size / 0x10_0000_0000_0000 < 2047);
        if n < 0 {
            assert((size + 0x8000_0000_0000_0000) / 0x10_0000_0000_0000 == size
                / 0x10_0000_0000_0000 + 2048);
        }
    }
}

} // verus!

/// An expression without the signs before it.
#[verus_spec(r =>
    ensures
        *r == unsigned_of(*node),
    decreases node,
)]
pub(super) fn unsigned(node: &Expr) -> &Expr {
    match &node.says {
        Says::Signed { of, .. } => unsigned(of),
        _ => node,
    }
}

/// Whether it compares.
#[verus_spec(r =>
    ensures
        r == anywhere(*node, is_comparison()),
    decreases node,
)]
pub(super) fn has_comparison(node: &Expr) -> bool {
    if matches!(node.says, Says::Compare(..)) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], is_comparison()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_comparison(parts[n]) {
            proof! { assert(anywhere(parts_of(*node)[n as int], is_comparison())); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether it has `and`, `or` or `not`.
#[verus_spec(r =>
    ensures
        r == anywhere(*node, is_connective()),
    decreases node,
)]
pub(super) fn has_connective(node: &Expr) -> bool {
    if matches!(node.says, Says::And(_) | Says::Or(_) | Says::Not(_)) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], is_connective()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_connective(parts[n]) {
            proof! { assert(anywhere(parts_of(*node)[n as int], is_connective())); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether an operand before the `end`th operator names a field.
#[verus_spec(r =>
    requires
        end < rest@.len(),
    ensures
        r == (names_a_field(*first) || exists|i: int|
            0 <= i < end && names_a_field((#[trigger] rest@[i]).1)),
)]
fn field_before(first: &Expr, rest: &[(Calc, Expr)], end: usize) -> bool {
    if reads_a_field(first) {
        return true;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= end < rest@.len(),
            !names_a_field(*first),
            forall|i: int| 0 <= i < n ==> !names_a_field((#[trigger] rest@[i]).1),
        decreases end - n,
    ))]
    while n < end {
        if reads_a_field(&rest[n].1) {
            return true;
        }
        n += 1;
    }
    false
}

/// Whether an operand is a whole factor that rounds no number beside `n`.
#[verus_spec(r =>
    ensures
        r == (whole_in(*of) matches Some(k) && n matches Some(n)
            && meaning::conditions::rounds_nothing(divides, k, n as int)),
)]
fn factor_is_exact(divides: bool, of: &Expr, n: Option<i64>) -> bool {
    match (literal_of(of), n) {
        (Some(Literal::Int(k)), Some(n)) => rounds_nothing(divides, k, n),
        _ => false,
    }
}

/// Whether a factor `k` beside the number `n` rounds no number.
#[verus_spec(r => ensures r == meaning::conditions::rounds_nothing(divides, k as int, n as int))]
fn rounds_nothing(divides: bool, k: i64, n: i64) -> bool {
    // Written so as to hold i64::MIN too.
    let size = if k >= 0 {
        k as u64
    } else {
        (-(k + 1)) as u64 + 1
    };
    let mut m = size;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            meaning::conditions::is_power_of_two(size as int)
                == meaning::conditions::is_power_of_two(m as int),
        decreases m,
    ))]
    while m > 1 && m % 2 == 0 {
        m /= 2;
    }
    m == 1 && (!divides || n != 0) || !divides && n == 0 && k != 0
}

/// The number on the other side once a factor `k` has moved to it: `n` divided by
/// it, or multiplied by a divisor, as doubles.
#[verus_spec(r =>
    requires
        k != 0,
    ensures
        r.means() == written_of(
            solved(divides, opentide_semantics::value::Value::Int(n as int), k as int),
        ),
        is_sound(r),
)]
fn solved_for(divides: bool, n: i64, k: i64) -> Literal {
    let x = real(n);
    let (of, by) = (Read::Real(x.to_bits()), Read::Int(k));
    let to = if divides {
        arithmetic(Operation::Multiply, &of, &by)
    } else {
        divide(&of, &by, Quotient::Real)
    };
    proof! { lemma_solved(divides, n as int, k as int, x.to_bits_spec()); }
    match to {
        Read::Real(bits) => {
            // 0 by a negative one is -0.0.
            let bits = if bits == 0 && (n < 0) != (k < 0) {
                MINUS
            } else {
                bits
            };
            let x = double(bits);
            proof! {
                assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
                assert(is_finite(MINUS));
                lemma_finite(x);
            }
            real_of(x)
        }
        _ => Literal::Null,
    }
}

verus! {

/// What solving computes from the double of a whole number: a finite double or
/// nothing, and the sign of that number is the sign of the double.
proof fn lemma_solved(divides: bool, n: int, k: int, bits: u64)
    requires
        k != 0,
        nearest_double(n, 1) == Some(bits),
    ensures
        ({
            let x = opentide_semantics::value::Value::Real(bits);
            let by = opentide_semantics::value::Value::Int(k);
            let to = if divides {
                opentide_semantics::number::arithmetic(
                    opentide_semantics::number::Operation::Multiply,
                    x,
                    by,
                )
            } else {
                opentide_semantics::number::divide(x, by, Quotient::Real)
            };
            &&& to matches opentide_semantics::value::Value::Real(r) ==> is_finite(r)
            &&& to is Real || to is Missing
            &&& meaning::values::is_below(x) == (n < 0)
            &&& opentide_semantics::number::real_value(n, 1) == x
        }),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let size = opentide_semantics::number::nearest_size(
        (if n < 0 {
            -n
        } else {
            n
        }) as nat,
        1,
    );
    assert(size < 2047 * two_to(52));
    let x = opentide_semantics::value::Value::Real(bits);
    let by = opentide_semantics::value::Value::Int(k);
    let (m, e) = opentide_semantics::number::fraction(x);
    assert forall|a: int, b: int| #![trigger nearest_double(a, b)]
        (nearest_double(a, b) matches Some(r) ==> is_finite(r)) by {
        lemma_nearest_finite(a, b);
    }
    assert(opentide_semantics::number::operand(x) == Some(x));
    assert(opentide_semantics::number::operand(by) == Some(by));
    if divides {
        assert(opentide_semantics::number::arithmetic(
            opentide_semantics::number::Operation::Multiply,
            x,
            by,
        ) == opentide_semantics::number::real_value(m * k, e * 1));
    } else {
        let (top, under) = opentide_semantics::number::ratio(x, by);
        assert(opentide_semantics::number::divide(x, by, Quotient::Real)
            == opentide_semantics::number::real_value(top, under));
    }
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// The kind of number an expression gives.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r.means() == number_kind(q, *node),
        decreases node,
    )]
    pub(super) fn kind(&self, node: &Expr) -> Kind {
        match &node.says {
            Says::Number(raw) => match written(raw) {
                Some(Literal::Int(_)) => Kind::Whole,
                Some(Literal::Real(..)) => Kind::Double,
                _ => Kind::Unknown,
            },
            Says::Field { name, .. } => {
                let name = self.stands_for(name);
                let ty = self.ty(name);
                if matches!(ty, Ty::Double) && self.is_float(name) {
                    Kind::Float
                } else {
                    of_type(ty)
                }
            }
            Says::Signed { of, .. } => self.kind(of),
            Says::Math(first, rest) => {
                proof! {
                    lemma_parts_smaller(*node);
                    assert(parts_of(*node)[0] == **first);
                }
                let mut kind = self.kind(first);
                let mut n = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n <= rest@.len(),
                        node.says == Says::Math(*first, *rest),
                        parts_of(*node).len() == rest@.len() + 1,
                        forall|q: Asked, w: World, at: Scope|
                            #![trigger self.fits(q, w, at)]
                            self.fits(q, w, at) ==> kind.means() == kind_of_parts(q, *node, (n + 1) as nat),
                    decreases rest@.len() - n,
                ))]
                while n < rest.len() {
                    proof! {
                        lemma_parts_smaller(*node);
                        assert(parts_of(*node)[n + 1] == rest@[n as int].1);
                    }
                    kind = common(kind, self.kind(&rest[n].1));
                    n += 1;
                }
                kind
            }
            Says::Call { name, args, .. } if calculation(name).is_some() => {
                if args.len() == 0 {
                    return Kind::Unknown;
                }
                proof! { lemma_parts_smaller(*node); }
                let mut kind = self.kind(&args[0]);
                let mut n = 1;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        1 <= n <= args@.len(),
                        parts_of(*node) == args@,
                        forall|q: Asked, w: World, at: Scope|
                            #![trigger self.fits(q, w, at)]
                            self.fits(q, w, at) ==> kind.means() == kind_of_parts(q, *node, n as nat),
                    decreases args@.len() - n,
                ))]
                while n < args.len() {
                    proof! { lemma_parts_smaller(*node); }
                    kind = common(kind, self.kind(&args[n]));
                    n += 1;
                }
                kind
            }
            Says::Call { name, .. } => of_type(self.gives(name)),
            _ => Kind::Unknown,
        }
    }

    /// Whether the mapping or the writing of a number says it is no whole one.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == double_typed(q, *node),
        decreases node,
    )]
    pub(super) fn double_typed(&self, node: &Expr) -> bool {
        match &node.says {
            Says::Number(raw) => matches!(written(raw), Some(Literal::Real(..))),
            Says::Field { name, .. } => matches!(self.ty(self.stands_for(name)), Ty::Double),
            Says::Signed { of, .. } => self.double_typed(of),
            Says::Math(first, rest) => {
                proof! {
                    lemma_parts_smaller(*node);
                    assert(parts_of(*node)[0] == **first);
                }
                if self.double_typed(first) {
                    return true;
                }
                let mut n = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n <= rest@.len(),
                        node.says == Says::Math(*first, *rest),
                        parts_of(*node).len() == rest@.len() + 1,
                        forall|q: Asked, w: World, at: Scope, i: int|
                            #![trigger self.fits(q, w, at), parts_of(*node)[i]]
                            self.fits(q, w, at) && 0 <= i < n + 1 ==> !double_typed(q, parts_of(*node)[i]),
                    decreases rest@.len() - n,
                ))]
                while n < rest.len() {
                    proof! {
                        lemma_parts_smaller(*node);
                        assert(parts_of(*node)[n + 1] == rest@[n as int].1);
                    }
                    if self.double_typed(&rest[n].1) {
                        return true;
                    }
                    n += 1;
                }
                false
            }
            Says::Call { name, args, .. } => {
                if calculation(name).is_none() {
                    return false;
                }
                proof! { lemma_parts_smaller(*node); }
                let mut n = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n <= args@.len(),
                        parts_of(*node) == args@,
                        node.says matches Says::Call { name: said, .. } && calc_of(said@) is Some,
                        forall|q: Asked, w: World, at: Scope, i: int|
                            #![trigger self.fits(q, w, at), parts_of(*node)[i]]
                            self.fits(q, w, at) && 0 <= i < n ==> !double_typed(q, parts_of(*node)[i]),
                    decreases args@.len() - n,
                ))]
                while n < args.len() {
                    proof! {
                        lemma_parts_smaller(*node);
                        assert(parts_of(*node)[n as int] == args@[n as int]);
                    }
                    if self.double_typed(&args[n]) {
                        return true;
                    }
                    n += 1;
                }
                false
            }
            _ => false,
        }
    }

    /// The same of a run, also of its first operators.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == (double_typed(q, *first) || exists|i: int|
                    0 <= i < rest@.len() && double_typed(q, (#[trigger] rest@[i]).1)),
    )]
    pub(super) fn double_run(&self, first: &Expr, rest: &[(Calc, Expr)]) -> bool {
        if self.double_typed(first) {
            return true;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= rest@.len(),
                forall|q: Asked, w: World, at: Scope, i: int|
                    #![trigger self.fits(q, w, at), rest@[i]]
                    self.fits(q, w, at) && 0 <= i < n ==> !double_typed(q, rest@[i].1),
            decreases rest@.len() - n,
        ))]
        while n < rest.len() {
            if self.double_typed(&rest[n].1) {
                return true;
            }
            n += 1;
        }
        false
    }

    /// Whether a list with a literal finds another number of what a script
    /// computes than `==` does, which rounds none and takes a sign and a factor
    /// over: `-x == 0.0` is `x == -0.0`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == another_in_a_list(q, *left, *value),
    )]
    pub(super) fn is_another_in_a_list(&self, left: &Expr, value: &Expr) -> bool {
        let (Some(literal), Some(again)) = (literal_of(value), literal_of(value)) else {
            return false;
        };
        let turned = matches!(left.says, Says::Signed { minus: true, .. });
        let kind = self.kind(left);
        // A whole 0 has no sign, beside whole numbers.
        let whole = matches!(literal, Literal::Int(_)) && matches!(kind, Kind::Whole);
        if turned && literal.is_zero() && !whole {
            return true;
        }
        if self
            .taken_over(left, Sign::Eq, value, Some(&literal))
            .is_some()
        {
            return true;
        }
        if matches!(kind, Kind::Unknown) {
            return is_fraction(&literal) || is_minus_zero(&literal);
        }
        let to = converted(kind, again);
        match numbers_in_order(&literal, &to) {
            Some(order) => !matches!(order, Ordering::Equal),
            None => false,
        }
    }

    /// Elasticsearch takes a whole number that multiplies or divides a `double`
    /// to the other side of a comparison with a whole number: `d * 49 == 1` is
    /// `d == 1.0 / 49`, which holds where the product is not 1.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> says_step(
                    r,
                    step_of(q, *left, double_typed(q, *right), whole_of_literal(literal)),
                    sign,
                    whole_of_literal(literal),
                ),
    )]
    pub(super) fn taken_over<'e>(
        &self,
        left: &'e Expr,
        sign: Sign,
        right: &Expr,
        literal: Option<&Literal>,
    ) -> Option<Over<'e>> {
        match &left.says {
            Says::Math(first, rest) => {
                if rest.len() == 1 {
                    self.scaled(rest[0].0, first, &rest[0].1, sign, right, literal)
                } else if rest.len() > 1 {
                    self.run_scaled(left, first, rest, right, literal)
                } else {
                    None
                }
            }
            Says::Call { name, args, .. } => match factor(name) {
                Some(calc) if args.len() == 2 => {
                    self.scaled(calc, &args[0], &args[1], sign, right, literal)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// A run of more operators that ends in `*` or `/`: what moves of it is not
    /// followed, so it is a box where computing it may give another answer.
    #[verus_spec(r =>
        requires
            left.says matches Says::Math(of, ops) && *of == *first && ops@ == rest@ && ops@.len() > 1,
        ensures
            r is None || r matches Some(Over::Unsaid),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> (r is None <==> step_of(
                    q,
                    *left,
                    double_typed(q, *right),
                    whole_of_literal(literal),
                ) is Stays) && (r is Some <==> step_of(
                    q,
                    *left,
                    double_typed(q, *right),
                    whole_of_literal(literal),
                ) is Asked),
    )]
    fn run_scaled<'e>(
        &self,
        left: &'e Expr,
        first: &Expr,
        rest: &[(Calc, Expr)],
        right: &Expr,
        literal: Option<&Literal>,
    ) -> Option<Over<'e>> {
        let last = rest[rest.len() - 1].0;
        if !matches!(last, Calc::Multiply | Calc::Divide)
            || self.double_typed(right)
            || matches!(self.kind(left), Kind::Whole)
        {
            return None;
        }
        let n = match literal {
            Some(Literal::Int(n)) => Some(*n),
            _ => None,
        };
        let mut len = rest.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len <= rest@.len(),
                left.says matches Says::Math(of, ops) && *of == *first && ops@ == rest@,
                rest@.len() > 1,
                rest@.last().0 is Multiply || rest@.last().0 is Divide,
                whole_of_literal(literal) == (match n {
                    Some(n) => Some(n as int),
                    None => None::<int>,
                }),
                forall|q: Asked, w: World, at: Scope|
                    #![trigger self.fits(q, w, at)]
                    self.fits(q, w, at) ==> !double_typed(q, *right) && !(number_kind(q, *left) is Whole),
                forall|q: Asked, w: World, at: Scope|
                    #![trigger self.fits(q, w, at)]
                    self.fits(q, w, at) ==> run_stays(q, *first, rest@, whole_of_literal(literal), len as nat)
                        == run_stays(q, *first, rest@, whole_of_literal(literal), rest@.len()),
            decreases len,
        ))]
        while len > 0 {
            let (op, next) = &rest[len - 1];
            if !matches!(op, Calc::Multiply | Calc::Divide) {
                return None;
            }
            if reads_a_field(next) {
                return if field_before(first, rest, len - 1)
                    || len == 1 && matches!(op, Calc::Multiply) && factor_is_exact(false, first, n)
                {
                    None
                } else {
                    Some(Over::Unsaid)
                };
            }
            if self.double_typed(next) || is_zero(next) {
                return None;
            }
            if !factor_is_exact(matches!(op, Calc::Divide), next, n) {
                return Some(Over::Unsaid);
            }
            len -= 1;
        }
        None
    }

    /// The same of one `*` or `/`.
    #[verus_spec(r =>
        ensures
            !(calc is Multiply || calc is Divide) ==> r is None,
            calc is Multiply || calc is Divide ==> forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> says_step(
                    r,
                    one_step(
                        q,
                        calc is Divide,
                        *first,
                        *next,
                        double_typed(q, *right),
                        whole_of_literal(literal),
                    ),
                    sign,
                    whole_of_literal(literal),
                ),
    )]
    fn scaled<'e>(
        &self,
        calc: Calc,
        first: &'e Expr,
        next: &'e Expr,
        sign: Sign,
        right: &Expr,
        literal: Option<&Literal>,
    ) -> Option<Over<'e>> {
        if !matches!(calc, Calc::Multiply | Calc::Divide) {
            return None;
        }
        // A number that is not whole is not taken over.
        if self.double_typed(right) {
            return None;
        }
        let (of, by) = if !reads_a_field(next) {
            (first, next)
        } else if !reads_a_field(first) {
            (next, first)
        } else {
            return None;
        };
        if self.double_typed(by) {
            return None;
        }
        let double = self.double_typed(of);
        // Whole numbers are computed as they are written.
        if !double && !matches!(self.kind(of), Kind::Unknown) {
            return None;
        }
        // `2 / d < 4` is taken for `2 < 4 * d`, whatever the sign of `d`.
        let divides = matches!(calc, Calc::Divide);
        if divides && !reads_a_field(first) {
            return Some(Over::Unsaid);
        }
        if is_zero(by) {
            return None;
        }
        let (Some(Literal::Int(k)), Some(Literal::Int(n))) = (literal_of(by), literal) else {
            // Elasticsearch works out what reads no field before it does this.
            return Some(Over::Unsaid);
        };
        // Of a field whose type nobody gave it is not known whether the factor
        // moves, which is one answer where it rounds nothing.
        if !double {
            return if rounds_nothing(divides, k, *n) {
                None
            } else {
                Some(Over::Unsaid)
            };
        }
        let sign = if k < 0 { mirrored(sign) } else { sign };
        Some(Over::Compared(of, sign, solved_for(divides, *n, k)))
    }
}

/// The kind of a number of a type.
#[verus_spec(r => ensures r.means() == meaning::conditions::kind_of_type(ty))]
fn of_type(ty: Ty) -> Kind {
    match ty {
        Ty::Int | Ty::Long => Kind::Whole,
        Ty::Double => Kind::Double,
        _ => Kind::Unknown,
    }
}
