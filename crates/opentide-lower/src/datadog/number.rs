//! What a comparison or an end of a range compares with: a number, a number with
//! a unit of time, or a text. And whether it writes what no page gives a meaning.
//!
//! What is proved: each function gives what `meaning` calls by the same name, for
//! every text. Dividing one double by another is the standard library's.

use opentide_mir::{Value as Read, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::value_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{is_exponent, is_number, leading, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, two_to};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;
use super::scan::{self, Letter};
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::told::value_in;

/// A number, as the query writes it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy)]
pub enum Num {
    /// A whole one.
    Int(i64),
    /// Any other.
    Real(f64),
}

#[verus_verify]
impl Num {
    #[rustfmt::skip]
    verus! {

/// Its value.
pub open spec fn means(self) -> Value {
    match self {
        Self::Int(n) => Value::Int(n as int),
        Self::Real(x) => Value::Real(x.to_bits_spec()),
    }
}

} // verus!
    /// It as a constant of a module.
    #[verus_spec(r =>
        ensures
            value_in(r) == Some(self.means()),
    )]
    pub const fn constant(self) -> Constant {
        match self {
            Self::Int(n) => Constant::Int(n),
            Self::Real(x) => Constant::Real(x),
        }
    }
}

/// What a comparison or an end of a range compares with.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy)]
pub enum Operand {
    /// A number.
    Number(Num),
    /// A number with a unit of time, and that unit in nanoseconds.
    Duration(Num, i64),
    /// Anything else.
    Other,
}

verus! {

impl Operand {
    /// What it is.
    pub open spec fn means(self) -> meaning::Operand {
        match self {
            Self::Number(n) => meaning::Operand::Number(n.means()),
            Self::Duration(n, unit) => meaning::Operand::Duration(n.means(), unit as int),
            Self::Other => meaning::Operand::Other,
        }
    }
}

} // verus!
/// A unit of a number, and how many nanoseconds it is.
#[verus_spec(r =>
    requires
        i < 12,
    ensures
        r.0@ == meaning::units()[i as int].0,
        r.1 == meaning::units()[i as int].1,
)]
const fn unit(i: usize) -> (&'static str, i64) {
    match i {
        0 => ("ns", 1),
        1 => ("us", 1_000),
        2 => ("µs", 1_000),
        3 => ("ms", 1_000_000),
        4 => ("s", 1_000_000_000),
        5 => ("min", 60_000_000_000),
        6 => ("m", 60_000_000_000),
        7 => ("h", 3_600_000_000_000),
        8 => ("days", 86_400_000_000_000),
        9 => ("day", 86_400_000_000_000),
        10 => ("d", 86_400_000_000_000),
        _ => ("w", 604_800_000_000_000),
    }
}

/// A unit a measure of time may have.
#[verus_spec(r =>
    requires
        i < 8,
    ensures
        r == meaning::measures()[i as int],
        0 < r,
)]
const fn measure(i: usize) -> i64 {
    match i {
        0 => 1,
        1 => 1_000,
        2 => 1_000_000,
        3 => 1_000_000_000,
        4 => 60_000_000_000,
        5 => 3_600_000_000_000,
        6 => 86_400_000_000_000,
        _ => 604_800_000_000_000,
    }
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn characters(of: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ =~= of@.take(iter.index() as int),
    ))]
    for c in of.chars() {
        out.push(c);
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Whether a text is written with the characters of a number, a digit first or
/// behind a `-`.
#[verus_spec(r =>
    ensures
        r == meaning::has_digits(text@),
)]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "the prover has no contract for a number made of a bool"
)]
fn has_digits(text: &str) -> bool {
    let all = characters(text);
    let from = if !all.is_empty() && all[0] == '-' {
        1
    } else {
        0
    };
    proof_decl! { let ghost digits = meaning::unsigned(text@); }
    proof! { assert(digits =~= text@.skip(from as int)); }
    if from >= all.len() || !all[from].is_ascii_digit() {
        return false;
    }
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            from <= i <= all.len(),
            from <= 1,
            digits == text@.skip(from as int),
            digits == meaning::unsigned(text@),
            digits.len() > 0 && '0' <= digits[0] <= '9',
            forall|k: int| 0 <= k < i - from ==> meaning::numeral(#[trigger] digits[k]),
        decreases all.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        proof! { assert(digits[i - from] == c); }
        if !(c.is_ascii_digit() || c == '.' || c == 'E' || c == '-') {
            proof! { assert(!meaning::numeral(digits[i - from])); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a double is a number, and no infinity.
#[verus_spec(r =>
    ensures
        r == is_finite(bits),
)]
pub fn finite(bits: u64) -> bool {
    let r = bits / 0x10_0000_0000_0000 % 2048 != 2047;
    proof! {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    }
    r
}

/// The double of some bits.
// unproved(library): the standard library's own
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.to_bits_spec() == bits,
)]
pub fn double(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// The number a text is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => meaning::number_of(text@) == Some(n.means()),
            None => meaning::number_of(text@) is None,
        },
)]
fn number(text: &str) -> Option<Num> {
    if !has_digits(text) {
        return None;
    }
    match read_number(text)? {
        Read::Int(n) => Some(Num::Int(n)),
        Read::Real(bits) if finite(bits) => Some(Num::Real(double(bits))),
        _ => None,
    }
}

/// What is before this at the end of a text.
#[verus_spec(r =>
    ensures
        ({
            let before = text@.len() - name@.len();
            match r {
                Some(of) => before >= 0 && text@.skip(before) == name@ && of@ == text@.take(before),
                None => !(before >= 0 && text@.skip(before) == name@),
            }
        }),
)]
fn without(text: &str, name: &str) -> Option<String> {
    let (all, own) = (characters(text), characters(name));
    if all.len() < own.len() {
        return None;
    }
    let before = all.len() - own.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            own@ == name@,
            before == all.len() - own.len(),
            own.len() <= all.len(),
            i <= own.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] own@[k] == all@[before + k],
        decreases own.len() - i
    ))]
    while i < own.len() {
        if all[before + i] != own[i] {
            proof! { assert(text@.skip(before as int)[i as int] != name@[i as int]); }
            return None;
        }
        i += 1;
    }
    proof! { assert(text@.skip(before as int) =~= name@); }
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            i <= before <= all.len(),
            out@ =~= text@.take(i as int),
        decreases before - i
    ))]
    while i < before {
        out.push(all[i]);
        i += 1;
    }
    Some(out)
}

/// What a text is.
#[verus_spec(r =>
    ensures
        r.means() == meaning::operand(text@),
)]
pub fn operand(text: &str) -> Operand {
    if let Some(n) = number(text) {
        return Operand::Number(n);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 12,
            meaning::number_of(text@) is None,
            meaning::with_unit(text@, 0) == meaning::with_unit(text@, i as int),
        decreases 12 - i
    ))]
    while i < 12 {
        let (name, unit) = unit(i);
        let before = without(text, name);
        let n = match &before {
            Some(before) => number(before),
            None => None,
        };
        if let Some(n) = n {
            return Operand::Duration(n, unit);
        }
        i += 1;
    }
    Operand::Other
}

verus! {

/// The digits that a text begins with are digits.
proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> '0' <= #[trigger] s[i] <= '9',
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] <= '9' {
        let rest = s.skip(1);
        lemma_leading(rest);
        assert forall|i: int| 0 <= i < leading(s) implies '0' <= #[trigger] s[i] <= '9' by {
            if i > 0 {
                assert(s[i] == rest[i - 1]);
            }
        }
    }
}

/// An exponent ends in a digit.
proof fn lemma_exponent(s: Text)
    requires
        s.len() > 0,
        is_exponent(s),
    ensures
        '0' <= s.last() <= '9',
{
    let digits = unsigned(s.skip(1));
    lemma_leading(digits);
    assert(digits[digits.len() - 1] == s.last());
}

/// No number ends in a letter.
proof fn lemma_no_number_ends_in_a_letter(t: Text)
    requires
        t.len() > 0,
        'a' <= t.last() <= 'z' || 'A' <= t.last() <= 'Z',
    ensures
        meaning::number_of(t) is None,
{
    if is_number(t) {
        let body = unsigned(t);
        lemma_leading(body);
        let whole = leading(body) as int;
        let rest = body.skip(whole);
        if rest.len() > 0 && rest[0] == '.' {
            let after = rest.skip(1);
            lemma_leading(after);
            let tail = after.skip(leading(after) as int);
            assert(body.last() == t.last());
            if tail.len() > 0 {
                lemma_exponent(tail);
                assert(tail.last() == body.last());
            } else if after.len() > 0 {
                assert(after[after.len() - 1] == body.last());
            } else {
                assert(rest[0] == body.last());
            }
        } else {
            assert(body.len() > 0);
            assert(body.last() == t.last());
            if rest.len() > 0 {
                lemma_exponent(rest);
                assert(rest.last() == body.last());
            } else {
                assert(body[whole - 1] == body.last());
            }
        }
    }
}

} // verus!
/// Whether it is an ASCII letter, written by itself.
#[verus_spec(r =>
    ensures
        r == meaning::latin(of),
)]
const fn latin(of: Letter) -> bool {
    match of {
        Letter::Plain(c) => c.is_ascii_alphabetic(),
        _ => false,
    }
}

/// Whether a term is a number with letters behind it that are no unit of time
/// that is read here.
#[verus_spec(r =>
    ensures
        r == meaning::odd_unit(of@),
)]
fn odd_unit(of: &[Letter]) -> bool {
    // Where the letters at its end begin: what is before them in a number ends in
    // none, so no other split of the term has one.
    let mut from = of.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= of.len(),
            meaning::lettered(of@, from as int),
        ensures
            from == 0 || !meaning::latin(of@[from - 1]),
        decreases from
    ))]
    while from > 0 {
        if !latin(of[from - 1]) {
            break;
        }
        from -= 1;
    }
    let mut before: Vec<Letter> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= from <= of.len(),
            before@ =~= of@.take(i as int),
        decreases from - i
    ))]
    while i < from {
        before.push(of[i]);
        i += 1;
    }
    let odd = from < of.len()
        && number(&scan::text(&before)).is_some()
        && matches!(operand(&scan::text(of)), Operand::Other);
    proof! {
        assert forall|at: int| 0 <= at < of@.len() && #[trigger] meaning::lettered(of@, at) && meaning::number_of(meaning::text_of(of@.take(at))) is Some implies at == from by {
            if at < from {
                assert(meaning::latin(of@[from - 1]));
            }
            if at > from {
                assert(meaning::latin(of@[at - 1]));
                assert(of@.take(at).drop_last() =~= of@.take(at - 1));
                let text = meaning::text_of(of@.take(at));
                assert(of@.take(at).last() == of@[at - 1]);
                assert(text =~= meaning::text_of(of@.take(at - 1)) + meaning::shown(of@[at - 1]));
                lemma_no_number_ends_in_a_letter(text);
            }
        }
    }
    odd
}

/// Whether a comparison or an end of a range writes what no page gives a
/// meaning.
#[verus_spec(r =>
    ensures
        r == meaning::odd_bound(text@),
)]
pub fn odd_bound(text: &str) -> bool {
    let of = scan::read(text);
    scan::has(&of, '!') || odd_unit(&of)
}

/// A number of one unit in another, as a double.
// unproved(library): Verus has no arithmetic of doubles
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.means() == meaning::quotient(of.means(), unit as int, measure as int),
)]
#[expect(
    clippy::cast_precision_loss,
    reason = "a measure that is not a whole number is a double"
)]
fn quotient(of: Num, unit: i64, measure: i64) -> Num {
    let n = match of {
        Num::Int(n) => n as f64,
        Num::Real(n) => n,
    };
    Num::Real(n * unit as f64 / measure as f64)
}

verus! {

/// A multiple's opposite is one too.
proof fn lemma_opposite(a: int, by: int)
    requires
        by > 0,
        a % by == 0,
    ensures
        (-a) % by == 0,
        (-a) / by == -(a / by),
{
    let q = a / by;
    lemma_fundamental_div_mod(a, by);
    assert(-a == (-q) * by + 0) by (nonlinear_arith)
        requires
            a == by * q + a % by,
            a % by == 0,
    ;
    lemma_fundamental_div_mod_converse(-a, by, -q, 0);
}

} // verus!
/// A number of one unit in the `nth` unit of a measure: a whole one where it is.
#[verus_spec(r =>
    requires
        nth < 8,
        0 < unit <= 604_800_000_000_000,
    ensures
        r.means() == meaning::in_measure(of.means(), unit as int, meaning::measures()[nth as int]),
)]
pub fn in_measure(of: Num, unit: i64, nth: usize) -> Num {
    let measure = measure(nth);
    if let Num::Int(n) = of {
        proof! {
            assert(-0x8000_0000_0000_0000 * 604_800_000_000_000 <= n * unit <= 0x8000_0000_0000_0000 * 604_800_000_000_000)
                by (nonlinear_arith)
                requires
                    -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff,
                    0 < unit <= 604_800_000_000_000,
            ;
        }
        let all = i128::from(n) * i128::from(unit);
        // A division of whole numbers below zero rounds towards it.
        let (minus, size) = if all < 0 { (true, -all) } else { (false, all) };
        let by = i128::from(measure);
        proof! {
            if all as int % by as int == 0 {
                lemma_opposite(all as int, by as int);
            }
            if (-(all as int)) % (by as int) == 0 {
                lemma_opposite(-(all as int), by as int);
            }
        }
        if size % by == 0 {
            let whole = size / by;
            let whole = if minus { -whole } else { whole };
            if let Ok(whole) = i64::try_from(whole) {
                return Num::Int(whole);
            }
        }
    }
    quotient(of, unit, measure)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_double_is_its_bits() {
        assert_eq!(double(0x3ff8_0000_0000_0000).to_bits(), 1.5_f64.to_bits());
        assert_eq!(double(1 << 63).to_bits(), (-0.0_f64).to_bits());
    }

    #[test]
    fn a_measure_that_is_not_whole_is_a_double() {
        let bits = |of: Num, unit: i64, measure: i64| match quotient(of, unit, measure) {
            Num::Real(n) => n.to_bits(),
            Num::Int(n) => panic!("{n}"),
        };
        assert_eq!(bits(Num::Int(3), 1_000, 2_000), 1.5_f64.to_bits());
        assert_eq!(bits(Num::Real(-0.5), 60, 1), (-30.0_f64).to_bits());
        assert_eq!(bits(Num::Int(1), 1, 4), 0.25_f64.to_bits());
    }
}
