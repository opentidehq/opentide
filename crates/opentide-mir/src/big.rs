//! Whole numbers of any size, for arithmetic that is exact until it is rounded
//! once (specs/mir.md, "Functions").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{numbers, two_to};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
#[cfg(verus_keep_ghost)]
use crate::rules::{lemma_cuts, lemma_two_to};

/// A whole number from 0 on: its digits in base 2^32, the lowest first. Zeros
/// at the end say nothing.
#[verus_verify]
pub(crate) struct Big {
    /// The digits.
    digits: Vec<u32>,
}

verus! {

/// 2^32.
pub open(crate) spec fn base() -> nat {
    0x1_0000_0000
}

/// The number some digits write.
pub open(crate) spec fn number_of(of: Seq<u32>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        of[0] as nat + base() * number_of(of.skip(1))
    }
}

/// The base to a power.
pub open(crate) spec fn weight(many: nat) -> nat
    decreases many,
{
    if many == 0 {
        1
    } else {
        base() * weight((many - 1) as nat)
    }
}

impl Big {
    /// The number it is.
    pub closed spec fn is(self) -> nat {
        number_of(self.digits@)
    }

    /// How many digits it holds.
    pub closed spec fn held(self) -> nat {
        self.digits@.len()
    }

    /// The number its digits from a place on write.
    pub closed spec fn from(self, i: int) -> nat {
        beyond(self.digits@, i)
    }
}

/// One digit more at the end.
proof fn lemma_more(of: Seq<u32>, last: u32)
    ensures
        number_of(of.push(last)) == number_of(of) + last * weight(of.len()),
        weight(of.len()) >= 1,
    decreases of.len(),
{
    let all = of.push(last);
    if of.len() == 0 {
        assert(all.skip(1) =~= Seq::empty());
        assert(number_of(all.skip(1)) == 0);
        assert(number_of(all) == all[0] as nat + base() * 0);
        assert(weight(0) == 1);
        assert(last * 1 == last) by (nonlinear_arith);
    } else {
        let rest = of.skip(1);
        assert(all.skip(1) =~= rest.push(last));
        lemma_more(rest, last);
        let (w, l) = (weight(rest.len()), last as nat);
        assert(base() * (number_of(rest) + l * w) == base() * number_of(rest) + l * (base() * w))
            by (nonlinear_arith);
        assert(base() * w >= 1) by (nonlinear_arith)
            requires
                w >= 1,
                base() >= 1,
        ;
        assert(all[0] == of[0]);
        assert(weight(of.len()) == base() * w);
    }
}

/// The digits from a place on, with that one apart.
proof fn lemma_from(of: Seq<u32>, i: int)
    requires
        0 <= i <= of.len(),
    ensures
        i < of.len() ==> number_of(of.skip(i)) == of[i] + base() * number_of(of.skip(i + 1)),
        i == of.len() ==> number_of(of.skip(i)) == 0,
        of.skip(0) == of,
{
    assert(of.skip(0) =~= of);
    if i < of.len() {
        assert(of.skip(i).skip(1) =~= of.skip(i + 1));
    }
}

} // verus!

/// A digit of a number; 0 past its end.
#[verus_spec(r =>
    ensures
        r == if i < of@.len() { of@[i as int] } else { 0 },
)]
fn at(of: &Vec<u32>, i: usize) -> u32 {
    if i < of.len() { of[i] } else { 0 }
}

verus! {

/// The digits from a place on, which may lie past the end.
pub open(crate) spec fn beyond(of: Seq<u32>, i: int) -> nat {
    if i <= of.len() {
        number_of(of.skip(i))
    } else {
        0
    }
}

/// With the digit there apart.
proof fn lemma_beyond(of: Seq<u32>, i: int)
    requires
        0 <= i,
    ensures
        beyond(of, i) == (if i < of.len() {
            of[i] as nat
        } else {
            0
        }) + base() * beyond(of, i + 1),
        beyond(of, 0) == number_of(of),
        i >= of.len() ==> beyond(of, i) == 0,
{
    lemma_from(of, 0);
    if i <= of.len() {
        lemma_from(of, i);
    }
}

} // verus!

#[verus_verify]
impl Big {
    /// A number of 128 bits.
    #[verus_spec(r =>
        ensures
            r.is() == n,
    )]
    pub(crate) fn of(n: u128) -> Big {
        let mut digits: Vec<u32> = Vec::new();
        let mut rest = n;
        proof! { assert(rest * 1 == rest) by (nonlinear_arith); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                number_of(digits@) + rest * weight(digits@.len()) == n,
            decreases rest,
        ))]
        while rest > 0 {
            #[expect(clippy::cast_possible_truncation, reason = "a digit")]
            let digit = (rest % 0x1_0000_0000) as u32;
            proof! {
                lemma_more(digits@, digit);
                let (w, q, d) = (weight(digits@.len()), rest / 0x1_0000_0000, digit as nat);
                assert(rest * w == d * w + q * (base() * w)) by (nonlinear_arith)
                    requires
                        rest == q * base() + d;
            }
            digits.push(digit);
            rest /= 0x1_0000_0000;
        }
        proof! { assert(0 * weight(digits@.len()) == 0) by (nonlinear_arith); }
        Big { digits }
    }

    /// The same number again.
    #[verus_spec(r =>
        ensures
            r.is() == self.is(),
    )]
    pub(crate) fn again(&self) -> Big {
        Big {
            digits: self.digits.clone(),
        }
    }

    /// How many digits it has, without the zeros at its end; a guess and no
    /// more to whoever uses it.
    #[verus_spec(r =>
        ensures
            r <= self.held(),
    )]
    pub(crate) fn length(&self) -> usize {
        let mut many = self.digits.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                many <= self.digits@.len(),
            decreases many,
        ))]
        while many > 0 && self.digits[many - 1] == 0 {
            many -= 1;
        }
        many
    }

    /// How many digits it holds, zeros at its end among them.
    #[verus_spec(r =>
        ensures
            self.from(r as int) == 0,
            self.from(0) == self.is(),
    )]
    pub(crate) fn many(&self) -> usize {
        proof! { lemma_beyond(self.digits@, self.digits@.len() as int); }
        proof! { lemma_beyond(self.digits@, 0); }
        self.digits.len()
    }

    /// One digit, which the number from there on ends in.
    #[verus_spec(r =>
        ensures
            self.from(i as int) == r + base() * self.from(i + 1),
    )]
    pub(crate) fn digit(&self, i: usize) -> u32 {
        proof! { lemma_beyond(self.digits@, i as int); }
        at(&self.digits, i)
    }

    /// Which power of 2 it is, if it is one of a usual size.
    #[verus_spec(r =>
        ensures
            r matches Some(k) ==> self.is() == two_to(k as nat),
    )]
    pub(crate) fn as_power(&self) -> Option<u32> {
        let many = self.length();
        if many == 0 || many > 0x1_0000 {
            return None;
        }
        #[expect(clippy::cast_possible_truncation, reason = "it is small")]
        let mut power = (many - 1) as u32 * 32;
        let mut last = self.digit(many - 1);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                power <= 0x20_0000 + 32 * 32,
                power + last <= 0x1_2000_0000,
            decreases last,
        ))]
        while last > 1 && power < 0x20_0000 {
            last /= 2;
            power += 1;
        }
        proof! { assert(1 * two_to(power as nat) == two_to(power as nat)) by (nonlinear_arith); }
        if matches!(self.cmp(&Big::of(1).doubled(power)), Ordering::Equal) {
            Some(power)
        } else {
            None
        }
    }

    /// How two numbers stand.
    #[verus_spec(r =>
        ensures
            r == ordering(numbers(self.is() as int, other.is() as int)),
    )]
    pub(crate) fn cmp(&self, other: &Big) -> Ordering {
        let (a, b) = (&self.digits, &other.digits);
        let mut i = if a.len() > b.len() { a.len() } else { b.len() };
        proof! {
            lemma_beyond(a@, i as int);
            lemma_beyond(b@, i as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a@ == self.digits@,
                b@ == other.digits@,
                beyond(a@, i as int) == beyond(b@, i as int),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            proof! {
                lemma_beyond(a@, i as int);
                lemma_beyond(b@, i as int);
                lemma_apart(a@, b@, i as int);
            }
            let here = at(a, i).cmp(&at(b, i));
            if !matches!(here, Ordering::Equal) {
                return here;
            }
        }
        proof! {
            lemma_beyond(a@, 0);
            lemma_beyond(b@, 0);
        }
        Ordering::Equal
    }

    /// The sum.
    #[verus_spec(r =>
        ensures
            r.is() == self.is() + other.is(),
    )]
    pub(crate) fn plus(&self, other: &Big) -> Big {
        let (a, b) = (&self.digits, &other.digits);
        let many = if a.len() > b.len() { a.len() } else { b.len() };
        let mut digits: Vec<u32> = Vec::with_capacity(many);
        let mut carry: u64 = 0;
        let mut i: usize = 0;
        proof! {
            lemma_beyond(a@, 0);
            lemma_beyond(b@, 0);
            let n = (carry + beyond(a@, 0) + beyond(b@, 0)) as int;
            assert(weight(0) == 1 && n * 1 == n) by { assert(n * 1 == n) by (nonlinear_arith); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a@ == self.digits@,
                b@ == other.digits@,
                many >= a@.len(),
                many >= b@.len(),
                i <= many,
                digits@.len() == i,
                carry <= 1,
                number_of(digits@) + (carry + beyond(a@, i as int) + beyond(b@, i as int))
                    * weight(i as nat) == self.is() + other.is(),
            decreases many - i,
        ))]
        while i < many {
            let sum = u64::from(at(a, i)) + u64::from(at(b, i)) + carry;
            #[expect(clippy::cast_possible_truncation, reason = "a digit")]
            let digit = (sum % 0x1_0000_0000) as u32;
            proof! {
                lemma_beyond(a@, i as int);
                lemma_beyond(b@, i as int);
                lemma_more(digits@, digit);
                let (x, y) = (beyond(a@, i + 1), beyond(b@, i + 1));
                let (w, q, d) = (weight(i as nat), sum as nat / base(), digit as nat);
                assert((sum + base() * x + base() * y) * w == d * w + (q + x + y) * (base() * w))
                    by (nonlinear_arith)
                    requires
                        sum == q * base() + d;
            }
            digits.push(digit);
            carry = sum / 0x1_0000_0000;
            i += 1;
        }
        #[expect(clippy::cast_possible_truncation, reason = "1 at most")]
        let last = carry as u32;
        proof! {
            lemma_beyond(a@, i as int);
            lemma_beyond(b@, i as int);
            lemma_more(digits@, last);
        }
        digits.push(last);
        Big { digits }
    }

    /// What is left of it without another number.
    #[verus_spec(r =>
        requires
            other.is() <= self.is(),
        ensures
            r.is() == self.is() - other.is(),
    )]
    pub(crate) fn minus(&self, other: &Big) -> Big {
        let (a, b) = (&self.digits, &other.digits);
        let many = if a.len() > b.len() { a.len() } else { b.len() };
        let mut digits: Vec<u32> = Vec::with_capacity(many);
        let mut lent: u64 = 0;
        let mut i: usize = 0;
        proof! {
            lemma_beyond(a@, 0);
            lemma_beyond(b@, 0);
            let n = beyond(a@, 0) - beyond(b@, 0) - lent;
            assert(weight(0) == 1 && n * 1 == n) by { assert(n * 1 == n) by (nonlinear_arith); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a@ == self.digits@,
                b@ == other.digits@,
                many >= a@.len(),
                many >= b@.len(),
                i <= many,
                digits@.len() == i,
                lent <= 1,
                number_of(digits@) + (beyond(a@, i as int) - beyond(b@, i as int) - lent)
                    * weight(i as nat) == self.is() - other.is(),
            decreases many - i,
        ))]
        while i < many {
            let sum = 0x1_0000_0000 + u64::from(at(a, i)) - u64::from(at(b, i)) - lent;
            #[expect(clippy::cast_possible_truncation, reason = "a digit")]
            let digit = (sum % 0x1_0000_0000) as u32;
            proof! {
                lemma_beyond(a@, i as int);
                lemma_beyond(b@, i as int);
                lemma_more(digits@, digit);
                let (x, y) = (beyond(a@, i + 1) as int, beyond(b@, i + 1) as int);
                let (w, q, d) = (weight(i as nat) as int, sum as int / base() as int, digit as int);
                let z = base() as int;
                assert((sum - z + z * x - z * y) * w == d * w + (x - y - (1 - q)) * (z * w))
                    by (nonlinear_arith)
                    requires
                        sum == q * z + d;
            }
            digits.push(digit);
            lent = 1 - sum / 0x1_0000_0000;
            i += 1;
        }
        proof! {
            lemma_beyond(a@, i as int);
            lemma_beyond(b@, i as int);
            lemma_below(digits@);
            let w = weight(i as nat) as int;
            assert(-(lent as int) * w == if lent == 0 { 0 } else { -w }) by (nonlinear_arith)
                requires lent <= 1;
        }
        Big { digits }
    }

    /// The product with one digit, and a digit added.
    #[verus_spec(r =>
        ensures
            r.is() == self.is() * by + more,
    )]
    pub(crate) fn times_digit(&self, by: u32, more: u32) -> Big {
        let a = &self.digits;
        let mut digits: Vec<u32> = Vec::with_capacity(a.len());
        let mut carry: u64 = u64::from(more);
        let mut i: usize = 0;
        proof! {
            lemma_beyond(a@, 0);
            assert((carry + number_of(a@) * by) * 1 == carry + number_of(a@) * by) by (nonlinear_arith);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a@ == self.digits@,
                i <= a@.len(),
                digits@.len() == i,
                carry < 0x1_0000_0000,
                number_of(digits@) + (carry + beyond(a@, i as int) * by) * weight(i as nat)
                    == self.is() * by + more,
            decreases a@.len() - i,
        ))]
        while i < a.len() {
            proof! {
                assert(a@[i as int] * by <= 0xffff_ffff * 0xffff_ffff) by (nonlinear_arith)
                    requires
                        a@[i as int] <= 0xffff_ffff,
                        by <= 0xffff_ffff;
            }
            let sum = u64::from(a[i]) * u64::from(by) + carry;
            #[expect(clippy::cast_possible_truncation, reason = "a digit")]
            let digit = (sum % 0x1_0000_0000) as u32;
            proof! {
                lemma_beyond(a@, i as int);
                lemma_more(digits@, digit);
                let (x, c, n) = (beyond(a@, i + 1), a@[i as int] as nat, by as nat);
                let (w, q, d, z) = (weight(i as nat), sum as nat / base(), digit as nat, base());
                assert((carry + (c + z * x) * n) * w == d * w + (q + x * n) * (z * w))
                    by (nonlinear_arith)
                    requires
                        c * n + carry == q * z + d;
            }
            digits.push(digit);
            carry = sum / 0x1_0000_0000;
            i += 1;
        }
        #[expect(clippy::cast_possible_truncation, reason = "a digit")]
        let last = carry as u32;
        proof! {
            lemma_beyond(a@, i as int);
            lemma_more(digits@, last);
            assert((carry + 0 * by) * weight(i as nat) == carry * weight(i as nat)) by (nonlinear_arith);
        }
        digits.push(last);
        Big { digits }
    }

    /// The product.
    #[verus_spec(r =>
        ensures
            r.is() == self.is() * other.is(),
    )]
    pub(crate) fn times(&self, other: &Big) -> Big {
        let b = &other.digits;
        let mut out = Big { digits: Vec::new() };
        let mut i = b.len();
        proof! {
            lemma_beyond(b@, i as int);
            assert(self.is() * 0 == 0) by (nonlinear_arith);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                b@ == other.digits@,
                i <= b@.len(),
                out.is() == self.is() * beyond(b@, i as int),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            proof_decl! { let ghost was = out.is(); }
            let up = out.up_a_digit();
            out = up.plus(&self.times_digit(b[i], 0));
            proof! {
                lemma_beyond(b@, i as int);
                let (x, y, c, z) = (self.is(), beyond(b@, i + 1), b@[i as int] as nat, base());
                assert(x * (c + z * y) == z * (x * y) + x * c) by (nonlinear_arith);
            }
        }
        proof! { lemma_beyond(b@, 0); }
        out
    }

    /// Times 2^32.
    #[verus_spec(r =>
        ensures
            r.is() == base() * self.is(),
    )]
    fn up_a_digit(&self) -> Big {
        let mut digits: Vec<u32> = Vec::with_capacity(self.digits.len());
        digits.push(0);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.digits@.len(),
                digits@.len() == i + 1,
                digits@[0] == 0,
                forall|k: int| 0 <= k < i ==> digits@[k + 1] == #[trigger] self.digits@[k],
            decreases self.digits@.len() - i,
        ))]
        while i < self.digits.len() {
            digits.push(self.digits[i]);
            i += 1;
        }
        proof! { assert(digits@.skip(1) =~= self.digits@); }
        Big { digits }
    }

    /// Times 2^32 so many times.
    #[verus_spec(r =>
        ensures
            r.is() == self.is() * weight(many as nat),
    )]
    fn up_digits(&self, many: u32) -> Big {
        let mut digits: Vec<u32> = Vec::with_capacity(self.digits.len());
        let mut i: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= many,
                digits@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] digits@[k] == 0,
            decreases many - i,
        ))]
        while i < many {
            digits.push(0);
            i += 1;
        }
        proof_decl! { let ghost zeros = digits@; }
        let mut i: usize = 0;
        proof! { assert(digits@ =~= zeros + self.digits@.take(0)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.digits@.len(),
                digits@ == zeros + self.digits@.take(i as int),
            decreases self.digits@.len() - i,
        ))]
        while i < self.digits.len() {
            digits.push(self.digits[i]);
            i += 1;
            proof! { assert(digits@ =~= zeros + self.digits@.take(i as int)); }
        }
        proof! {
            assert(self.digits@.take(i as int) =~= self.digits@);
            lemma_zeros(zeros, self.digits@);
        }
        Big { digits }
    }

    /// The same number without the zeros at its end. Sums and products add
    /// some, which would add up over many steps.
    #[verus_spec(r =>
        ensures
            r.is() == self.is(),
    )]
    pub(crate) fn short(self) -> Big {
        let mut digits = self.digits;
        let mut many = digits.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                many == digits@.len(),
                number_of(digits@) == self.is(),
            decreases many,
        ))]
        while many > 0 && digits[many - 1] == 0 {
            proof! {
                let less = digits@.drop_last();
                assert(digits@ =~= less.push(0u32));
                lemma_more(less, 0);
                assert(0 * weight(less.len()) == 0);
            }
            digits.pop();
            many -= 1;
        }
        Big { digits }
    }

    /// Without its lowest digits, and whether they said anything.
    #[verus_spec(r =>
        ensures
            r.0.is() * weight(many as nat) <= self.is() < (r.0.is() + 1) * weight(many as nat),
            r.1 == (self.is() != r.0.is() * weight(many as nat)),
    )]
    fn down_digits(&self, many: usize) -> (Big, bool) {
        let mut digits: Vec<u32> = Vec::new();
        let mut i: usize = many;
        proof! {
            lemma_lower(self.digits@, many as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i >= many,
                i <= self.digits@.len() || i == many,
                digits@.len() == i - many,
                forall|k: int| 0 <= k < digits@.len() ==> #[trigger] digits@[k] == self.digits@[k + many],
            decreases self.digits@.len() - i,
        ))]
        while i < self.digits.len() {
            digits.push(self.digits[i]);
            i += 1;
        }
        proof! {
            if many <= self.digits@.len() {
                assert(digits@ =~= self.digits@.skip(many as int));
            } else {
                assert(digits@ =~= Seq::empty());
            }
        }
        let out = Big { digits }.short();
        let mut more = false;
        let mut i: usize = 0;
        proof_decl! { let ghost low = self.digits@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                low == self.digits@,
                i <= low.len(),
                i <= many,
                more == exists|k: int| 0 <= k < i && #[trigger] low[k] != 0,
            decreases low.len() - i,
        ))]
        while i < self.digits.len() && i < many {
            if self.digits[i] != 0 {
                more = true;
            }
            i += 1;
        }
        proof! { lemma_rest(low, many as int, more); }
        (out, more)
    }

    /// The whole part of its quotient by a power of 2, and whether anything is
    /// left.
    #[verus_spec(r =>
        ensures
            r.0.is() * two_to(power as nat) <= self.is() < (r.0.is() + 1) * two_to(power as nat),
            r.1 == (self.is() != r.0.is() * two_to(power as nat)),
    )]
    pub(crate) fn halved(&self, power: u32) -> (Big, bool) {
        let (many, part) = (power / 32, power % 32);
        let up = 32 - part;
        let (out, more) = self.doubled(up).down_digits(many as usize + 1);
        proof! {
            let digits = many as nat + 1;
            lemma_weight(digits);
            lemma_two_to(power as nat, up as nat);
            assert(32 * digits == power + up);
            let (n, q, a, b) = (self.is(), out.is(), two_to(power as nat), two_to(up as nat));
            lemma_two_to(up as nat, 0);
            assert((q * a) * b == q * (a * b) && ((q + 1) * a) * b == (q + 1) * (a * b))
                by (nonlinear_arith);
            assert(q * a <= n < (q + 1) * a) by (nonlinear_arith)
                requires
                    (q * a) * b <= n * b < ((q + 1) * a) * b,
                    b >= 1;
            assert((n * b != (q * a) * b) == (n != q * a)) by (nonlinear_arith)
                requires
                    b >= 1;
        }
        (out, more)
    }

    /// Times a power of 2.
    #[verus_spec(r =>
        ensures
            r.is() == self.is() * two_to(power as nat),
    )]
    pub(crate) fn doubled(&self, power: u32) -> Big {
        let (many, power) = (power / 32, power % 32);
        proof! {
            lemma_weight(many as nat);
            lemma_two_to(32 * many as nat, power as nat);
            let (x, y, z) = (self.is(), weight(many as nat), two_to(power as nat));
            assert((x * y) * z == x * (y * z)) by (nonlinear_arith);
        }
        let mut by: u32 = 1;
        let mut i: u32 = 0;
        proof! {
            assert(two_to(0) == 1);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= power < 32,
                by == two_to(i as nat),
            decreases power - i,
        ))]
        while i < power {
            proof! {
                crate::rules::lemma_grows((i + 1) as nat, 31);
                assert(two_to(31) == 0x8000_0000) by (compute);
            }
            by *= 2;
            i += 1;
        }
        if many == 0 {
            proof! { assert(self.is() * 1 == self.is()) by (nonlinear_arith); }
            return self.times_digit(by, 0);
        }
        self.up_digits(many).times_digit(by, 0)
    }
}

verus! {

/// Two numbers that agree above a place stand as they do from it on.
proof fn lemma_apart(a: Seq<u32>, b: Seq<u32>, i: int)
    requires
        0 <= i,
        beyond(a, i + 1) == beyond(b, i + 1),
    ensures
        ({
            let x = if i < a.len() {
                a[i]
            } else {
                0
            };
            let y = if i < b.len() {
                b[i]
            } else {
                0
            };
            &&& x < y ==> number_of(a) < number_of(b)
            &&& x > y ==> number_of(a) > number_of(b)
        }),
{
    lemma_lower(a, i);
    lemma_lower(b, i);
    lemma_beyond(a, i);
    lemma_beyond(b, i);
    let (x, y) = (beyond(a, i) as int, beyond(b, i) as int);
    let w = weight(i as nat) as int;
    assert((x + 1) * w == x * w + w && (y + 1) * w == y * w + w) by (nonlinear_arith);
    if x < y {
        assert(x * w + w <= y * w) by (nonlinear_arith)
            requires
                x + 1 <= y,
                w >= 0,
        ;
    }
    if x > y {
        assert(y * w + w <= x * w) by (nonlinear_arith)
            requires
                y + 1 <= x,
                w >= 0,
        ;
    }
}

/// What stands below a place is less than its weight.
proof fn lemma_lower(of: Seq<u32>, i: int)
    requires
        0 <= i,
    ensures
        beyond(of, i) * weight(i as nat) <= number_of(of) < (beyond(of, i) + 1) * weight(i as nat),
    decreases i,
{
    if i == 0 {
        lemma_beyond(of, 0);
        let x = beyond(of, 0);
        assert(x * 1 == x && (x + 1) * 1 == x + 1) by (nonlinear_arith);
    } else {
        lemma_lower(of, i - 1);
        lemma_beyond(of, i - 1);
        let (x, y) = (beyond(of, i - 1) as int, beyond(of, i) as int);
        let (w, z) = (weight((i - 1) as nat) as int, base() as int);
        let n = number_of(of) as int;
        assert(y * (z * w) <= n < (y + 1) * (z * w)) by (nonlinear_arith)
            requires
                x * w <= n < (x + 1) * w,
                z * y <= x < z * y + z,
                w >= 0,
        ;
    }
}

/// What stands below a place is nothing when each digit there is 0.
proof fn lemma_rest(of: Seq<u32>, many: int, more: bool)
    requires
        0 <= many,
        more == exists|k: int| 0 <= k < many && k < of.len() && #[trigger] of[k] != 0,
    ensures
        more == (number_of(of) != beyond(of, many) * weight(many as nat)),
    decreases many,
{
    let less = many - 1;
    if many == 0 {
        lemma_beyond(of, 0);
        assert(beyond(of, 0) * 1 == beyond(of, 0));
    } else {
        lemma_beyond(of, less);
        lemma_lower(of, less);
        let before = exists|k: int| 0 <= k < less && k < of.len() && #[trigger] of[k] != 0;
        lemma_rest(of, less, before);
        let d = if less < of.len() {
            of[less] as int
        } else {
            0
        };
        assert(more == (before || d != 0));
        let (y, w, z) = (beyond(of, many) as int, weight(less as nat) as int, base() as int);
        lemma_beyond(of, 0);
        lemma_grown(less as nat);
        assert((d + z * y) * w == d * w + y * (z * w)) by (nonlinear_arith);
        assert(d * w >= 0 && (d != 0 ==> d * w > 0) && (d == 0 ==> d * w == 0)) by (nonlinear_arith)
            requires
                d >= 0,
                w >= 1,
        ;
    }
}

/// A power of the base is at least 1.
proof fn lemma_grown(many: nat)
    ensures
        weight(many) >= 1,
    decreases many,
{
    if many > 0 {
        lemma_grown((many - 1) as nat);
        let w = weight((many - 1) as nat);
        assert(base() * w >= 1) by (nonlinear_arith)
            requires
                w >= 1,
                base() >= 1,
        ;
    }
}

/// Some digits write less than the weight of the next.
proof fn lemma_below(of: Seq<u32>)
    ensures
        number_of(of) < weight(of.len()),
{
    lemma_lower(of, of.len() as int);
    lemma_beyond(of, of.len() as int);
    let w = weight(of.len());
    assert((0 + 1) * w == w) by (nonlinear_arith);
}

/// Zeros below a number multiply it.
proof fn lemma_zeros(zeros: Seq<u32>, of: Seq<u32>)
    requires
        forall|k: int| 0 <= k < zeros.len() ==> #[trigger] zeros[k] == 0,
    ensures
        number_of(zeros + of) == number_of(of) * weight(zeros.len()),
    decreases zeros.len(),
{
    let n = number_of(of);
    if zeros.len() == 0 {
        assert(zeros + of =~= of);
        assert(n * 1 == n) by (nonlinear_arith);
    } else {
        let rest = zeros.skip(1);
        assert((zeros + of).skip(1) =~= rest + of);
        assert forall|k: int| 0 <= k < rest.len() implies #[trigger] rest[k] == 0 by {
            assert(rest[k] == zeros[k + 1]);
        }
        lemma_zeros(rest, of);
        assert((zeros + of)[0] == zeros[0]);
        let w = weight(rest.len());
        assert(base() * (n * w) == n * (base() * w)) by (nonlinear_arith);
    }
}

/// The base to a power is a power of 2.
proof fn lemma_weight(many: nat)
    ensures
        weight(many) == two_to(32 * many),
    decreases many,
{
    if many == 0 {
        assert(two_to(0) == 1);
    } else {
        lemma_weight((many - 1) as nat);
        lemma_cuts();
        lemma_two_to(32, (32 * (many - 1)) as nat);
    }
}

} // verus!
