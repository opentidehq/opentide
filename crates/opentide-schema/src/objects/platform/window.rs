//! The count in a window or a duration as a platform block writes it (`30m`,
//! `2h`, `1D`): ASCII digits, the first not `0`.
//!
//! Proved with Verus (#2649, `.agents/skills/verus/SKILL.md`):
//! [`positive_count`] accepts exactly a positive count, and gives its value
//! saturated at `u64::MAX` and whether it fits, for every input, without a
//! panic or an overflow. The windows of Exabeam, Google SecOps, Microsoft
//! Defender and SentinelOne state their contracts in the terms below.

use vstd::prelude::*;

/// A positive count (one ASCII digit or more, the first not `0`): its value
/// saturated at `u64::MAX`, and whether it fits in a `u64`. `None` for any
/// other bytes.
#[verus_spec(r =>
    ensures
        r == (if positive_digits(digits@) {
            Some((saturated(decimal(digits@) as int), decimal(digits@) <= u64::MAX))
        } else {
            None
        }),
)]
pub fn positive_count(digits: &[u8]) -> Option<(u64, bool)> {
    if digits.is_empty() || digits[0] == b'0' {
        return None;
    }
    let mut value: u64 = 0;
    let mut fits = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < digits.len(),
            digits@[0] != 0x30,
            0 <= i <= digits.len(),
            forall|j: int| 0 <= j < i ==> is_digit(#[trigger] digits@[j]),
            value == saturated(decimal(digits@.take(i as int)) as int),
            fits == (decimal(digits@.take(i as int)) <= u64::MAX),
        decreases digits.len() - i,
    ))]
    while i < digits.len() {
        let b = digits[i];
        let d = match b {
            b'0'..=b'9' => u64::from(b - b'0'),
            _ => {
                proof! { assert(!is_digit(digits@[i as int])); }
                return None;
            }
        };
        proof! {
            assert(digits@.take(i + 1).drop_last() == digits@.take(i as int));
            lemma_digit(decimal(digits@.take(i as int)), d, value, fits);
        }
        fits = fits && value <= (u64::MAX - d) / 10;
        value = value.saturating_mul(10).saturating_add(d);
        i += 1;
    }
    proof! { assert(digits@.take(digits.len() as int) == digits@); }
    Some((value, fits))
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `b` is an ASCII digit.
pub open spec fn is_digit(b: u8) -> bool {
    0x30 <= b <= 0x39
}

/// Whether `digits` write a positive count: one ASCII digit or more, the
/// first not `0`.
pub open spec fn positive_digits(digits: Seq<u8>) -> bool {
    &&& digits.len() > 0
    &&& digits[0] != 0x30
    &&& forall|i: int| 0 <= i < digits.len() ==> is_digit(#[trigger] digits[i])
}

/// The number ASCII digits write, most significant first: a left fold.
pub open spec fn decimal(digits: Seq<u8>) -> nat
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        decimal(digits.drop_last()) * 10 + (digits.last() - 0x30) as nat
    }
}

/// `n`, or `u64::MAX` when `n` is past it.
pub open spec fn saturated(n: int) -> u64 {
    if n <= u64::MAX {
        n as u64
    } else {
        u64::MAX
    }
}

/// The value of a count in `unit`s, `factor` minutes or seconds each:
/// `None` unless `digits` are a positive count; the true value, or
/// `u64::MAX` past it.
pub open spec fn scaled(digits: Seq<u8>, factor: nat) -> Option<u64> {
    if positive_digits(digits) {
        Some(saturated((decimal(digits) * factor) as int))
    } else {
        None
    }
}

/// One more digit: the saturated value and whether it fits follow the true
/// one.
pub(crate) proof fn lemma_digit(n: nat, d: u64, value: u64, fits: bool)
    requires
        d <= 9,
        value == saturated(n as int),
        fits == (n <= u64::MAX),
    ensures
        value.saturating_mul(10).saturating_add(d) == saturated(n * 10 + d),
        (fits && value <= (u64::MAX - d) / 10) == (n * 10 + d <= u64::MAX),
{
}

/// A saturated count times a positive factor is the saturated product.
pub proof fn lemma_scale(n: nat, factor: u64)
    requires
        factor >= 1,
    ensures
        saturated(n as int).saturating_mul(factor) == saturated(n * factor),
{
    if n <= u64::MAX {
        assert(n * factor >= n) by (nonlinear_arith)
            requires
                factor >= 1,
        ;
    } else {
        assert(u64::MAX * factor >= u64::MAX && n * factor >= n) by (nonlinear_arith)
            requires
                factor >= 1,
        ;
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::positive_count;

    /// The kernel agrees with `str::parse` on every count it accepts: the
    /// value when it fits, `u64::MAX` (and no fit) past it.
    #[test]
    fn a_positive_count_is_its_value_saturated() {
        for (text, expected) in [
            ("1", Some((1, true))),
            ("30", Some((30, true))),
            ("18446744073709551615", Some((u64::MAX, true))),
            ("18446744073709551616", Some((u64::MAX, false))),
            ("99999999999999999999999", Some((u64::MAX, false))),
            ("", None),
            ("0", None),
            ("01", None),
            ("+1", None),
            ("-1", None),
            ("1 ", None),
            ("1a", None),
            ("٣", None),
        ] {
            assert_eq!(positive_count(text.as_bytes()), expected, "{text}");
            if let Some((value, true)) = expected {
                assert_eq!(text.parse::<u64>().ok(), Some(value));
            }
        }
    }
}
