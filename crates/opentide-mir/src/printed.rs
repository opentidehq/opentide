//! `format_number` (specs/mir.md, "Functions").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{real_halves, zeros};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    fraction as formal_fraction, number as formal_number, rounded, ten_to, towards_zero,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_upper, decimal, last_digits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means, two_to};
use opentide_semantics::words::{Half, Negative, Whole};

use crate::big::Big;
use crate::leftover::leftover;
use crate::numeral::number;
use crate::ratio::{Ratio, Signed, fraction};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::read::characters;
#[cfg(verus_keep_ghost)]
use crate::sized::{lemma_even, lemma_tens};
use crate::sized::{settled, tens};
use crate::texts::cut_out;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;
use crate::wording::{cased, text};
use crate::write::hex;

verus! {

/// One digit more: what is left of a number, after a unit so many times
/// larger, is that digit's units and what is left of them.
proof fn lemma_digit(top: nat, unit: nat, base: nat, d: nat, rest: nat)
    requires
        unit > 0,
        2 <= base,
        rest < unit,
        top % (unit * base) == d * unit + rest,
    ensures
        d < base,
        top % unit == rest,
        top / unit % base == d,
        top / unit / base == top / (unit * base),
{
    let ten = unit * base;
    assert(ten > 0) by (nonlinear_arith)
        requires
            ten == unit * base,
            unit > 0,
            base >= 2,
    ;
    let q = top / ten;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(top as int, ten as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(top as int, ten as int);
    assert(d < base) by (nonlinear_arith)
        requires
            d * unit + rest < unit * base,
    ;
    let all = q * base + d;
    assert(top == all * unit + rest) by (nonlinear_arith)
        requires
            top == ten * q + (d * unit + rest),
            ten == unit * base,
            all == q * base + d,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        top as int,
        unit as int,
        all as int,
        rest as int,
    );
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        all as int,
        base as int,
        q as int,
        d as int,
    );
}

/// A number's decimal digits are its digits in base 10.
proof fn lemma_decimal(n: nat)
    ensures
        formal::in_base(n, 10) == decimal(n),
    decreases n,
{
    if n >= 10 {
        lemma_decimal(n / 10);
    }
}

} // verus!

/// How often a unit is in a number that is less than so many of them, and what
/// is left.
#[verus_spec(r =>
    requires
        2 <= _base <= 16,
        unit.is() > 0,
        top.is() < unit.is() * _base,
    ensures
        r.0 < _base,
        r.1.is() < unit.is(),
        top.is() == r.0 * unit.is() + r.1.is(),
)]
fn times_in(top: Big, unit: &Big, _base: u32) -> (u8, Big) {
    let mut rest = top;
    let mut many: u8 = 0;
    proof_decl! { let ghost (all, one) = (rest.is(), unit.is()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 <= _base <= 16,
            one == unit.is(),
            one > 0,
            all < one * _base,
            many < _base,
            all == many * one + rest.is(),
        ensures
            rest.is() < one,
        decreases rest.is(),
    ))]
    while !matches!(rest.cmp(unit), Ordering::Less) {
        proof! {
            assert(many + 1 < _base) by (nonlinear_arith)
                requires
                    many * one + rest.is() < one * _base,
                    rest.is() >= one,
                    one > 0;
            assert((many + 1) * one == many * one + one) by (nonlinear_arith);
        }
        rest = rest.minus(unit);
        many += 1;
    }
    (many, rest)
}

/// Writes how many units a number has, in a base; what is left of it.
#[verus_spec(r =>
    requires
        2 <= base <= 16,
        unit.is() > 0,
    ensures
        final(out)@ == old(out)@ + formal::in_base(top.is() / unit.is(), base as nat),
        r.is() == top.is() % unit.is(),
    decreases top.is() / unit.is(),
)]
fn units(out: &mut Vec<char>, top: &Big, unit: &Big, base: u32) -> Big {
    let next = unit.times_digit(base, 0);
    proof_decl! { let ghost (n, u, b) = (top.is(), unit.is(), base as nat); }
    proof! {
        vstd::arithmetic::div_mod::lemma_div_denominator(n as int, u as int, b as int);
        assert(u * b > 0) by (nonlinear_arith) requires u > 0, b >= 2;
        vstd::arithmetic::div_mod::lemma_mod_bound(n as int, (u * b) as int);
    }
    let small = matches!(top.cmp(&next), Ordering::Less);
    let left = if small {
        proof! {
            vstd::arithmetic::div_mod::lemma_small_mod(n, u * b);
            vstd::arithmetic::div_mod::lemma_basic_div(n as int, (u * b) as int);
        }
        top.again()
    } else {
        proof! {
            vstd::arithmetic::div_mod::lemma_div_non_zero(n as int, (u * b) as int);
            vstd::arithmetic::div_mod::lemma_div_decreases((n / u) as int, b as int);
        }
        units(out, top, &next, base)
    };
    proof_decl! { let ghost before = out@; }
    let (d, rest) = times_in(left, unit, base);
    proof! { lemma_digit(n, u, b, d as nat, rest.is()); }
    out.push(hex(d));
    proof! {
        let all = n / u;
        if small {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(all as int, b as int);
            assert(all / b == 0);
            assert(b * (all / b) == 0) by (nonlinear_arith) requires all / b == 0;
            assert(all == d);
        } else {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(all as int, b as int);
            assert(all >= b) by (nonlinear_arith)
                requires all == b * (all / b) + all % b, all / b >= 1, all % b >= 0, b > 0;
        }
        assert(out@ =~= old(out)@ + formal::in_base(all, b));
    }
    rest
}

/// Writes the last so many decimal digits of how many units a number has.
#[verus_spec(r =>
    requires
        unit.is() > 0,
        top.is() < unit.is() * ten_to(many as nat),
    ensures
        final(out)@ == old(out)@ + last_digits((top.is() / unit.is()) as int, many as nat),
        r.is() == top.is() % unit.is(),
    decreases many,
)]
fn last(out: &mut Vec<char>, top: &Big, unit: &Big, many: u32) -> Big {
    if many == 0 {
        proof! {
            assert(ten_to(0) == 1);
            assert(unit.is() * 1 == unit.is());
            vstd::arithmetic::div_mod::lemma_small_mod(top.is(), unit.is());
            assert(out@ =~= old(out)@ + last_digits((top.is() / unit.is()) as int, 0));
        }
        return top.again();
    }
    let next = unit.times_digit(10, 0);
    proof! {
        let less = ten_to((many - 1) as nat);
        assert(unit.is() * (10 * less) == (unit.is() * 10) * less) by (nonlinear_arith);
    }
    let left = last(out, top, &next, many - 1);
    proof! { vstd::arithmetic::div_mod::lemma_mod_bound(top.is() as int, next.is() as int); }
    let (d, rest) = times_in(left, unit, 10);
    proof! { lemma_digit(top.is(), unit.is(), 10, d as nat, rest.is()); }
    out.push(hex(d));
    proof! {
        assert(out@ =~= old(out)@ + last_digits((top.is() / unit.is()) as int, many as nat));
    }
    rest
}

/// Writes so many zeros.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + Seq::new(many as nat, |i: int| '0'),
)]
fn zeros(out: &mut Vec<char>, many: u64) {
    let mut i: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many,
            out@ =~= old(out)@ + Seq::new(i as nat, |i: int| '0'),
        decreases many - i,
    ))]
    while i < many {
        out.push('0');
        i += 1;
    }
}

verus! {

/// So wide at least, when a width is given.
pub open(crate) spec fn wide(s: Text, width: Option<u64>) -> Text {
    match width {
        Some(w) => formal::padded(s, w as nat),
        None => s,
    }
}

} // verus!

/// Writes some digits, "padded with zeros".
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + wide(of@, width),
)]
fn padded(out: &mut Vec<char>, of: &[char], width: Option<u64>) {
    if let Some(width) = width {
        let have = of.len() as u64;
        if have < width {
            zeros(out, width - have);
        }
    }
    proof! {
        if width is Some && of@.len() >= width->0 {
            assert(old(out)@ =~= old(out)@ + Seq::<char>::empty());
        }
    }
    all_of(out, of);
    proof! { assert(out@ =~= old(out)@ + wide(of@, width)); }
}

/// Writes some characters.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + of@,
)]
fn all_of(out: &mut Vec<char>, of: &[char]) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ =~= old(out)@ + of@.take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i]);
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
}

/// Writes the first so many digits with a separator between every three, from
/// the right.
#[verus_spec(
    requires
        to <= of@.len(),
    ensures
        final(out)@ == old(out)@ + formal::grouped(of@.take(to as int), by@),
    decreases to,
)]
fn grouped(out: &mut Vec<char>, of: &[char], to: usize, by: &[char]) {
    let mut from: usize = 0;
    proof_decl! { let ghost s = of@.take(to as int); }
    if to > 3 {
        from = to - 3;
        grouped(out, of, from, by);
        all_of(out, by);
        proof! { assert(s.take(s.len() - 3) =~= of@.take(from as int)); }
    }
    proof_decl! { let ghost was = out@; }
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            s == of@.take(to as int),
            out@ =~= was + s.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
    }
    proof! {
        assert(s.subrange(from as int, to as int) =~= s.skip(from as int));
        assert(s.skip(0) =~= s);
        assert(out@ =~= old(out)@ + formal::grouped(s, by@));
    }
}

verus! {

/// Zeros at a number's end are its last digits, and change nothing before
/// them.
proof fn lemma_zeros(size: nat, k: nat, more: nat)
    ensures
        size * ten_to(more) / ten_to(k + more) == size / ten_to(k),
        last_digits((size * ten_to(more)) as int, k + more) == last_digits(size as int, k)
            + Seq::new(more, |i: int| '0'),
    decreases more,
{
    if more == 0 {
        assert(ten_to(0) == 1);
        assert(size * 1 == size);
        assert(last_digits(size as int, k) + Seq::new(0, |i: int| '0') =~= last_digits(
            size as int,
            k,
        ));
    } else {
        let less = (more - 1) as nat;
        lemma_zeros(size, k, less);
        let (all, tenth) = (size * ten_to(more), size * ten_to(less));
        assert(all == 10 * tenth) by (nonlinear_arith)
            requires
                all == size * (10 * ten_to(less)),
                tenth == size * ten_to(less),
        ;
        assert(all / 10 == tenth && all % 10 == 0);
        lemma_tens(k + less, k + less);
        vstd::arithmetic::div_mod::lemma_div_denominator(all as int, 10, ten_to(k + less) as int);
        assert(10 * ten_to(k + less) == ten_to(k + more));
        assert(last_digits(all as int, k + more) =~= last_digits(tenth as int, k + less).push('0'));
        assert(Seq::new(more, |i: int| '0') =~= Seq::new(less, |i: int| '0').push('0'));
        assert(last_digits(all as int, k + more) =~= last_digits(size as int, k) + Seq::new(
            more,
            |i: int| '0',
        ));
    }
}

/// So many more digits are zeros where the last ones say it all.
proof fn lemma_no_more(n: int, d: int, k: nat, more: nat)
    requires
        n >= 0,
        d > 0,
        ten_to(k) as int % d == 0,
    ensures
        rounded(n * ten_to(k), d, Half::Even) >= 0,
        rounded(n * ten_to(k + more), d, Half::Even) == rounded(n * ten_to(k), d, Half::Even)
            * ten_to(more),
{
    let c = ten_to(k) as int / d;
    let scale = ten_to(k) as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(scale, d);
    assert(c >= 0) by {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(scale, d);
    }
    assert(n * scale == (n * c) * d) by (nonlinear_arith)
        requires
            scale == d * c,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n * scale, d, n * c, 0);
    lemma_powers(k, more);
    let t = ten_to(more) as int;
    assert(n * (scale * t) == (n * c * t) * d) by (nonlinear_arith)
        requires
            scale == d * c,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n * (scale * t), d, n * c * t, 0);
    assert(n * c >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            c >= 0,
    ;
}

/// A sum of exponents is a product of powers.
proof fn lemma_powers(k: nat, more: nat)
    ensures
        ten_to(k + more) == ten_to(k) * ten_to(more),
    decreases more,
{
    if more == 0 {
        assert(ten_to(k) * 1 == ten_to(k));
    } else {
        lemma_powers(k, (more - 1) as nat);
        let (a, b) = (ten_to(k), ten_to((more - 1) as nat));
        assert(10 * (a * b) == a * (10 * b)) by (nonlinear_arith);
    }
}

} // verus!

/// The digits before the point and those after it, of a number rounded to so
/// many.
#[verus_spec(r =>
    requires
        of.under.is() > 0,
        ratio_of(*of).1 == 1 || ratio_of(*of).1 == two_to(1074),
    ensures
        ({
            let (n, d) = ratio_of(*of);
            let size = rounded(
                if n < 0 {
                    -n
                } else {
                    n
                } * ten_to(many as nat),
                d,
                Half::Even,
            );
            &&& r.0@ == decimal((size / ten_to(many as nat) as int) as nat)
            &&& r.1@ == last_digits(size, many as nat)
        }),
)]
#[expect(clippy::cast_possible_truncation, reason = "it is at most 1074")]
fn to_decimals(of: &Ratio, many: u64) -> (Vec<char>, Vec<char>) {
    // No double has more digits after its point.
    let k = if many > 1074 { 1074 } else { many as u32 };
    let power = tens(k);
    let top = Signed {
        minus: false,
        size: of.top.size.times(&power),
    };
    let size = settled(&top, &of.under, Half::Even);
    let unit = of.under.times(&power);
    let (mut front, mut rest) = (Vec::new(), Vec::new());
    proof_decl! {
        let ghost (n, d, p) = (of.top.size.is() as int, of.under.is() as int, power.is() as int);
        let ghost q = rounded(n * p, d, Half::Even);
    }
    proof! {
        lemma_rounded_above(n * p, d, n, p);
        lemma_tens(k as nat, k as nat);
        assert(q * d >= 0) by (nonlinear_arith) requires q >= 0, d > 0;
        assert(d * p > 0) by (nonlinear_arith) requires d > 0, p > 0;
    }
    let left = units(&mut front, &size.size, &unit, 10);
    let _ = last(&mut rest, &left, &of.under, k);
    zeros(&mut rest, many - u64::from(k));
    proof! {
        let more = (many - k) as nat;
        lemma_decimal(size.size.is() / unit.is());
        lemma_front(q, d, p);
        lemma_modulo(q as nat, p as nat, k as nat);
        if more > 0 {
            let c = lemma_even(1074, 1074);
            if d == 1 {
                vstd::arithmetic::div_mod::lemma_mod_self_0(1);
                assert(p % 1 == 0);
            } else {
                vstd::arithmetic::div_mod::lemma_mod_multiples_basic(c as int, d);
            }
            lemma_no_more(n, d, k as nat, more);
        } else {
            assert(ten_to(0) == 1);
        }
        lemma_zeros(q as nat, k as nat, more);
        assert(front@ =~= decimal((q / p) as nat));
        assert(rest@ =~= last_digits(q, k as nat) + Seq::new(more, |i: int| '0'));
    }
    (front, rest)
}

verus! {

/// A number that is not below 0 rounds to one that is not.
proof fn lemma_rounded_above(all: int, d: int, n: int, p: int)
    requires
        n >= 0,
        p >= 0,
        all == n * p,
        d > 0,
    ensures
        rounded(all, d, Half::Even) >= 0,
{
    assert(all >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            p >= 0,
            all == n * p,
    ;
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(all, d);
    assert(rounded(all, d, Half::Even) >= all / d);
}

/// A number and a unit, both so many times larger.
proof fn lemma_front(q: int, d: int, p: int)
    requires
        q >= 0,
        d > 0,
        p > 0,
    ensures
        (q * d) / (d * p) == q / p,
        (q * d) % (d * p) == (q % p) * d,
        (q % p) * d < d * p,
        ((q % p) * d) / d == q % p,
{
    let (a, b) = (q / p, q % p);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(q, p);
    assert(b * d < d * p && b * d >= 0) by (nonlinear_arith)
        requires
            0 <= b < p,
            d > 0,
    ;
    assert(q * d == a * (d * p) + b * d) by (nonlinear_arith)
        requires
            q == p * a + b,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(q * d, d * p, a, b * d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(b * d, d, b, 0);
}

/// The last digits are those of what a power of 10 leaves.
proof fn lemma_modulo(q: nat, p: nat, k: nat)
    requires
        p == ten_to(k),
    ensures
        last_digits((q % p) as int, k) == last_digits(q as int, k),
    decreases k,
{
    if k > 0 {
        let less = ten_to((k - 1) as nat);
        lemma_tens((k - 1) as nat, (k - 1) as nat);
        lemma_modulo(q / 10, less, (k - 1) as nat);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(q as int, 10, less as int);
        vstd::arithmetic::div_mod::lemma_mod_bound((q / 10) as int, less as int);
        let (a, b) = ((q / 10) % less, q % 10);
        assert(q % p == 10 * a + b);
        assert((q % p) / 10 == a && (q % p) % 10 == b);
    }
}

} // verus!

/// How a number is written.
#[verus_verify]
pub struct Layout<'a> {
    /// Its base: 2, 8, 10 or 16.
    pub base: u32,
    /// How wide, padded with zeros.
    pub width: Option<u64>,
    /// How many digits after the point.
    pub decimals: Option<u64>,
    /// Whether its letters are upper case.
    pub upper: bool,
    /// What stands between thousands.
    pub separator: Option<&'a str>,
    /// How a negative number is written.
    pub negative: Negative,
}

verus! {

/// A number as the definition writes it.
pub open(crate) spec fn formatted(v: Means, how: Layout<'_>) -> Means {
    formal::format_number(
        v,
        how.base as nat,
        match how.width {
            Some(n) => Some(n as nat),
            None => None,
        },
        match how.decimals {
            Some(n) => Some(n as nat),
            None => None,
        },
        how.upper,
        match how.separator {
            Some(s) => Some(s@),
            None => None,
        },
        how.negative,
    )
}

/// A whole number times a divisor, and back.
proof fn lemma_cut(n: int, d: int)
    requires
        d > 0,
    ensures
        ({
            let size = if n < 0 {
                -n
            } else {
                n
            };
            let q = towards_zero(n, d);
            &&& (size / d) * d == size - size % d
            &&& q == if n < 0 {
                -(size / d)
            } else {
                size / d
            }
            &&& size / d >= 0
        }),
{
    let size = if n < 0 {
        -n
    } else {
        n
    };
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(size, d);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(size, d);
    assert((size / d) * d == d * (size / d)) by (nonlinear_arith);
}

} // verus!

/// The whole number a fraction is cut to, as a base's digits, with a sign.
#[verus_spec(r =>
    requires
        2 <= how.base <= 16,
        how.base != 10,
        of.under.is() > 0,
    ensures
        ({
            let (n, d) = ratio_of(*of);
            let n = towards_zero(n, d);
            let n = match how.negative {
                Negative::Complement32 if n < 0 => n + two_to(32),
                Negative::Complement64 if n < 0 => n + two_to(64),
                _ => n,
            };
            let digits = formal::in_base(
                if n < 0 {
                    -n
                } else {
                    n
                } as nat,
                how.base as nat,
            );
            let digits = if how.upper {
                digits.map_values(|c: char| ascii_upper(c))
            } else {
                digits
            };
            r@ == if n < 0 {
                "-"@ + wide(digits, how.width)
            } else {
                wide(digits, how.width)
            }
        }),
)]
fn in_other_base(of: &Ratio, how: &Layout<'_>) -> Vec<char> {
    let by = Signed {
        minus: false,
        size: of.under.again(),
    };
    let size = Signed {
        minus: false,
        size: of.top.size.again(),
    };
    let rest = leftover(&size, &by, Whole::Floor);
    let cut = size.plus(&rest.turned());
    proof_decl! {
        let ghost (n, d) = ratio_of(*of);
        let ghost q = towards_zero(n, d);
    }
    proof! {
        lemma_cut(n, d);
        assert((-(size.size.is() as int / d)) * d == -((size.size.is() as int / d) * d)) by (nonlinear_arith);
    }
    let cut = if of.top.is_below() { cut.turned() } else { cut };
    proof! { assert(signed_of(cut) == q * d); }
    let more = match how.negative {
        Negative::Complement32 => Some(32),
        Negative::Complement64 => Some(64),
        Negative::Sign => None,
    };
    proof! { assert(q * d < 0 <==> q < 0) by (nonlinear_arith) requires d > 0; }
    let cut = match more {
        Some(power) if cut.is_below() => cut.plus(&Signed {
            minus: false,
            size: of.under.doubled(power),
        }),
        _ => cut,
    };
    proof_decl! {
        let ghost m = match how.negative {
            Negative::Complement32 if q < 0 => q + two_to(32),
            Negative::Complement64 if q < 0 => q + two_to(64),
            _ => q,
        };
    }
    proof! {
        assert((q + two_to(32)) * d == q * d + d * two_to(32)) by (nonlinear_arith);
        assert((q + two_to(64)) * d == q * d + d * two_to(64)) by (nonlinear_arith);
        assert(signed_of(cut) == m * d);
        assert(m * d < 0 <==> m < 0) by (nonlinear_arith) requires d > 0;
        assert((-m) * d == -(m * d)) by (nonlinear_arith);
        let size = if m < 0 { -m } else { m };
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(size * d, d, size, 0);
    }
    let mut digits: Vec<char> = Vec::new();
    let _ = units(&mut digits, &cut.size, &of.under, how.base);
    proof! {
        assert(digits@ =~= formal::in_base(if m < 0 { -m } else { m } as nat, how.base as nat));
    }
    if how.upper {
        digits = cased(digits.as_slice(), true);
    }
    let mut out: Vec<char> = Vec::new();
    if cut.is_below() {
        out.push('-');
    }
    padded(&mut out, digits.as_slice(), how.width);
    proof! {
        reveal_strlit("-");
        assert("-"@ =~= seq!['-']);
        assert(Seq::<char>::empty() + wide(digits@, how.width) =~= wide(digits@, how.width));
        assert(out@ =~= if m < 0 { "-"@ + wide(digits@, how.width) } else { wide(digits@, how.width) });
    }
    out
}

verus! {

/// The digits before a number's point and those after it, in base 10.
pub open(crate) spec fn halves(v: Means, decimals: Option<u64>) -> (Text, Text) {
    let (n, d) = formal_fraction(v);
    let size = if n < 0 {
        -n
    } else {
        n
    };
    match (v, decimals) {
        (_, Some(many)) => {
            let size = rounded(size * ten_to(many as nat), d, Half::Even);
            (decimal((size / ten_to(many as nat) as int) as nat), last_digits(size, many as nat))
        },
        (Means::Int(n), None) => (decimal(size as nat), Seq::empty()),
        (Means::Real(bits), None) => real_halves(bits),
        _ => (Seq::empty(), Seq::empty()),
    }
}

} // verus!

/// Puts zeros behind some characters.
#[verus_spec(
    requires
        many >= 0,
    ensures
        final(out)@ == old(out)@ + zeros(many as int),
)]
fn nothing(out: &mut Vec<char>, many: i32) {
    let mut i: i32 = 0;
    proof! { assert(out@ =~= old(out)@ + zeros(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= many,
            out@ == old(out)@ + zeros(i as int),
        decreases many - i,
    ))]
    while i < many {
        out.push('0');
        i += 1;
        proof! { assert(out@ =~= old(out)@ + zeros(i as int)); }
    }
}

/// All digits of a `real` before its point and after it.
#[verus_spec(r =>
    ensures
        (r.0@, r.1@) == real_halves(bits),
)]
fn own_halves(bits: u64) -> (Vec<char>, Vec<char>) {
    let (digits, point) = opentide_real::shortest(bits);
    let digits = characters(digits.as_str());
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        reason = "800 at most"
    )]
    let many = digits.len() as i32;
    if point <= 0 {
        let mut front: Vec<char> = Vec::new();
        front.push('0');
        let mut rest: Vec<char> = Vec::new();
        nothing(&mut rest, 0 - point);
        all_of(&mut rest, digits.as_slice());
        proof! {
            assert(front@ =~= seq!['0']);
            assert(rest@ =~= zeros(-point) + digits@);
        }
        (front, rest)
    } else if point < many {
        #[expect(clippy::cast_sign_loss, reason = "it is above 0")]
        let at = point as usize;
        let front = cut_out(digits.as_slice(), 0, at);
        let rest = cut_out(digits.as_slice(), at, digits.len());
        proof! {
            assert(front@ =~= digits@.take(point as int));
            assert(rest@ =~= digits@.skip(point as int));
        }
        (front, rest)
    } else {
        let mut front = digits;
        nothing(&mut front, point - many);
        (front, Vec::new())
    }
}

/// A number as text, in a base and a layout; `missing` for no number.
#[verus_spec(r =>
    requires
        2 <= how.base <= 16,
    ensures
        value_of(r) == formatted(value_of(*v), *how),
)]
pub fn format_number(v: &Value, how: &Layout<'_>) -> Value {
    let Some(v) = number(v) else {
        return Value::Missing;
    };
    let of = fraction(&v);
    if how.base != 10 {
        return text(&in_other_base(&of, how));
    }
    let (front, rest) = match (&v, how.decimals) {
        (_, Some(many)) => to_decimals(&of, many),
        (Value::Int(_), None) => {
            let mut front = Vec::new();
            let _ = units(&mut front, &of.top.size, &of.under, 10);
            proof! {
                lemma_decimal(of.top.size.is());
                assert(of.top.size.is() / 1 == of.top.size.is());
                assert(front@ =~= decimal(of.top.size.is()));
            }
            (front, Vec::new())
        }
        (Value::Real(bits), None) => own_halves(*bits),
        _ => (Vec::new(), Vec::new()),
    };
    proof! {
        assert(rest@.len() == 0 ==> rest@ =~= Seq::empty());
        assert((front@, rest@) == halves(value_of(v), how.decimals));
    }
    let mut out: Vec<char> = Vec::new();
    if of.top.is_below() {
        out.push('-');
    }
    proof_decl! { let ghost sign = out@; }
    let by = match how.separator {
        Some(by) => characters(by),
        None => Vec::new(),
    };
    if by.is_empty() {
        padded(&mut out, front.as_slice(), how.width);
    } else {
        grouped(&mut out, front.as_slice(), front.len(), by.as_slice());
        proof! { assert(front@.take(front@.len() as int) =~= front@); }
    }
    proof_decl! { let ghost before = out@; }
    if !rest.is_empty() {
        out.push('.');
        all_of(&mut out, rest.as_slice());
    }
    proof! {
        reveal_strlit("-");
        reveal_strlit(".");
        assert("-"@ =~= seq!['-']);
        assert("."@ =~= seq!['.']);
        assert(sign =~= if signed_of(of.top) < 0 { "-"@ } else { Seq::empty() });
        assert(out@ =~= before + (if rest@.len() == 0 { rest@ } else { "."@ + rest@ }));
    }
    text(&out)
}
