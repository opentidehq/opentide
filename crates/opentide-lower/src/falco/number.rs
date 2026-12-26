//! A constant of a condition as the whole number it is for its field.
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_unfold, lemma2_to64, pow2};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{decimal, in_64_bits, is_blank, unblanked, whole, wrapped};

/// Past every number of 64 bits, with a sign or without.
#[verus_verify]
pub(super) const PAST: u128 = 0x1_0000_0000_0000_0000;

/// The greatest and the least number of 64 bits with a sign.
#[verus_verify]
const MOST: i128 = 0x7fff_ffff_ffff_ffff;
#[verus_verify]
const LEAST: i128 = -MOST - 1;

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub(super) fn letters(of: &str) -> Vec<char> {
    let mut all: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@ == of@.take(iter.index() as int),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! { assert(of@.take(n + 1) =~= of@.take(n).push(c)); }
        all.push(c);
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    all
}

/// The value of the decimal digits from a place on, or `PAST` where it is that or
/// more; `None` where one of them is no digit.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match decimal(of@.skip(from as int)) {
            Some(n) => r == Some(if n >= PAST { PAST } else { n as u128 }),
            None => r is None,
        },
)]
pub(super) fn digits(of: &[char], from: usize) -> Option<u128> {
    let mut n: u128 = 0;
    let mut i = from;
    proof! { assert(of@.subrange(from as int, from as int) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            n <= PAST,
            decimal(of@.subrange(from as int, i as int)) matches Some(d) && n == if d >= PAST { PAST as int } else { d as int },
        decreases of@.len() - i
    ))]
    while i < of.len() {
        let c = of[i];
        proof! {
            let (now, before) = (of@.subrange(from as int, i + 1), of@.subrange(from as int, i as int));
            assert(now.drop_last() =~= before);
            assert(now.last() == c);
        }
        if !c.is_ascii_digit() {
            proof! { lemma_no_digits(of@.skip(from as int), i - from + 1); }
            return None;
        }
        let digit = c as u128 - '0' as u128;
        n = n * 10 + digit;
        if n > PAST {
            n = PAST;
        }
        i += 1;
    }
    proof! { assert(of@.subrange(from as int, of@.len() as int) =~= of@.skip(from as int)); }
    Some(n)
}

/// A whole number as libsinsp reads one: blanks and a sign may stand before it,
/// and what does not fit the bits of the field wraps round, so that `-1` is the
/// greatest number of an unsigned field.
#[verus_spec(r =>
    requires
        0 < bits <= 64,
    ensures
        match whole(value@) {
            Some(n) => r matches Some(k) && k == wrapped(in_64_bits(n, signed), signed, bits),
            None => r is None,
        },
)]
#[expect(
    clippy::cast_possible_wrap,
    clippy::manual_clamp,
    reason = "every number here is proved to fit"
)]
pub(super) fn whole_number(value: &str, signed: bool, bits: u8) -> Option<i128> {
    let all = letters(value);
    let mut i = 0;
    proof! { assert(all@.skip(0) =~= all@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            unblanked(all@.skip(i as int)) == unblanked(all@),
        ensures
            i <= all@.len(),
            unblanked(all@) == all@.skip(i as int),
        decreases all@.len() - i
    ))]
    while i < all.len() && matches!(all[i], ' ' | '\t' | '\n' | '\r' | '\u{b}' | '\u{c}') {
        proof! { assert(all@.skip(i as int).skip(1) =~= all@.skip(i + 1)); }
        i += 1;
    }
    let sign = i < all.len() && (all[i] == '-' || all[i] == '+');
    let below = sign && all[i] == '-';
    let from = if sign { i + 1 } else { i };
    proof! {
        if sign {
            assert(all@.skip(i as int).skip(1) =~= all@.skip(from as int));
        }
    }
    if from == all.len() {
        return None;
    }
    let size = digits(all.as_slice(), from)? as i128;
    // Past 64 bits C gives the greatest, or the least.
    let read: i128 = if signed {
        let read = if below { -size } else { size };
        if read > MOST {
            MOST
        } else if read < LEAST {
            LEAST
        } else {
            read
        }
    } else if size > PAST as i128 - 1 {
        PAST as i128 - 1
    } else if below && size > 0 {
        proof! { lemma_mod(-size as int, -1, PAST - size, PAST as int); }
        PAST as i128 - size
    } else {
        proof! { lemma_mod(size as int, 0, size as int, PAST as int); }
        size
    };
    Some(wrap(read, signed, bits))
}

/// A number in some bits: what does not fit wraps round.
#[verus_spec(r =>
    requires
        0 < bits <= 64,
        i64::MIN <= n <= u64::MAX,
    ensures
        r == wrapped(n as int, signed, bits),
)]
#[expect(
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "every number here is proved to fit"
)]
fn wrap(n: i128, signed: bool, bits: u8) -> i128 {
    let all = values_of(bits);
    let kept = if n >= 0 {
        (n as u128 % all as u128) as i128
    } else {
        let past = ((-(n + 1)) as u128 % all as u128) as i128;
        proof! {
            let m = -(n + 1);
            let (q, a) = (m as int / all as int, all as int);
            assert(m == q * a + past) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m as int, a); }
            assert(n == (-q - 1) * a + (a - 1 - past)) by (nonlinear_arith)
                requires n == -(m + 1), m == q * a + past;
            lemma_mod(n as int, -q - 1, a - 1 - past, a);
        }
        all - 1 - past
    };
    proof! { assert(kept == n as int % all as int); }
    if signed && kept >= all / 2 {
        kept - all
    } else {
        kept
    }
}

/// How many values some bits have.
#[verus_spec(r =>
    requires
        0 < bits <= 64,
    ensures
        r == pow2(bits as nat),
        2 <= r <= PAST,
)]
fn values_of(bits: u8) -> i128 {
    let mut all: i128 = 1;
    let mut i: u8 = 0;
    proof! { lemma2_to64(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < bits <= 64,
            i <= bits,
            all == pow2(i as nat),
            1 <= all <= PAST,
            i > 0 ==> all >= 2,
        decreases bits - i
    ))]
    while i < bits {
        proof! {
            lemma_pow2_unfold((i + 1) as nat);
            lemma2_to64();
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(i as nat, 64);
        }
        all *= 2;
        i += 1;
        proof! {
            if i < 64 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(i as nat, 64);
            }
        }
    }
    all
}

verus! {

/// What is left of a number that is this many times another and that much more.
proof fn lemma_mod(n: int, times: int, left: int, all: int)
    requires
        n == times * all + left,
        0 <= left < all,
    ensures
        n % all == left,
{
    lemma_fundamental_div_mod_converse(n, all, times, left);
}

/// No number in some bits is less than the least of 64.
pub(super) proof fn lemma_least(n: int, signed: bool, bits: u8)
    requires
        0 < bits <= 64,
    ensures
        wrapped(n, signed, bits) >= i64::MIN,
{
    let all = pow2(bits as nat) as int;
    lemma2_to64();
    if bits < 64 {
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(bits as nat, 64);
    }
    vstd::arithmetic::power2::lemma_pow2_pos(bits as nat);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, all);
}

/// A text that starts with what is no number is none.
proof fn lemma_no_digits(s: Seq<char>, n: int)
    requires
        0 <= n <= s.len(),
        decimal(s.take(n)) is None,
    ensures
        decimal(s) is None,
    decreases s.len(),
{
    if n < s.len() {
        assert(s.drop_last().take(n) =~= s.take(n));
        lemma_no_digits(s.drop_last(), n);
    } else {
        assert(s.take(n) =~= s);
    }
}

} // verus!
