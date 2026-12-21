//! Deadlines, and sums of a user's timeouts: total for every `Duration`,
//! `Duration::MAX` included (`--timeout 1e300`, an SDK caller's
//! `QueryRequest.timeout`), and monotone in the timeout.
//!
//! Proved with Verus (#2663, `.agents/skills/verus/SKILL.md`): the
//! arithmetic is done on nanoseconds as `u128` (a `Duration` is at most
//! [`MAX_NANOS`] of them), where [`sum_nanos`] and [`times_nanos`] are the
//! sum and the product capped at the longest `Duration`, and
//! [`horizon_nanos`] is a deadline's distance from now, the timeout capped at
//! [`FAR_NANOS`]: none of them can overflow or panic, and each is monotone
//! in its arguments (`cargo xtask verify`). [`sum`], [`times`], [`horizon`]
//! and [`deadline_after`] are the thin edge that turns a `Duration` into
//! nanoseconds (`Duration::as_nanos`) and back ([`duration`]: the proved
//! split [`split_nanos`], then `Duration::new`), and adds the horizon to the
//! clock (`Instant::checked_add`).
//! A normal build erases the specs and proofs.

use std::time::Duration;

use vstd::prelude::*;

/// Nanoseconds in a second.
#[verus_verify]
pub const NANOS_PER_SEC: u128 = 1_000_000_000;

/// The longest `Duration` in nanoseconds: `u64::MAX` seconds and
/// 999 999 999 nanoseconds.
#[verus_verify]
pub const MAX_NANOS: u128 = 18_446_744_073_709_551_615_999_999_999;

/// The most whole seconds a `Duration` holds: `u64::MAX`.
#[verus_verify]
pub const MAX_SECS: u128 = 18_446_744_073_709_551_615;

/// The farthest a deadline is set from now, in nanoseconds: 30 years,
/// tokio's own far future.
#[verus_verify]
pub const FAR_NANOS: u128 = 946_080_000_000_000_000;

/// `a + b`, at most [`MAX_NANOS`], for every `a` and `b`.
#[verus_spec(r => ensures r == capped_sum(a as int, b as int))]
pub fn sum_nanos(a: u128, b: u128) -> u128 {
    if a >= MAX_NANOS || b >= MAX_NANOS - a {
        MAX_NANOS
    } else {
        a + b
    }
}

/// `a * k`, at most [`MAX_NANOS`], for every `a` and `k`.
#[verus_spec(r => ensures r == capped_product(a as int, k as int))]
pub fn times_nanos(a: u128, k: u32) -> u128 {
    if k == 0 {
        proof! {
            assert(a * k == 0) by (nonlinear_arith)
                requires
                    k == 0,
            ;
        }
        return 0;
    }
    let k = u128::from(k);
    let most = MAX_NANOS / k;
    proof! {
        lemma_quotient_bounds(MAX_NANOS as int, k as int);
    }
    if a > most {
        proof! {
            assert(a * k >= (most + 1) * k) by (nonlinear_arith)
                requires
                    a >= most + 1,
                    k >= 1,
            ;
        }
        MAX_NANOS
    } else {
        proof! {
            assert(a * k <= most * k) by (nonlinear_arith)
                requires
                    a <= most,
                    k >= 1,
            ;
        }
        a * k
    }
}

/// A deadline's distance from now: `limit`, at most [`FAR_NANOS`].
#[verus_spec(r => ensures r == horizon_of(limit as int), r <= FAR_NANOS)]
pub fn horizon_nanos(limit: u128) -> u128 {
    if limit <= FAR_NANOS { limit } else { FAR_NANOS }
}

/// `n` nanoseconds as whole seconds and the nanoseconds under one, when
/// the seconds fit a `u64` (`n` is at most [`MAX_NANOS`]): `s * 10^9 + sub
/// == n`, `sub < 10^9`. `None` past the longest `Duration`.
#[expect(
    clippy::cast_possible_truncation,
    reason = "proved: the seconds fit a `u64` and the nanoseconds are under 10^9"
)]
#[verus_spec(r =>
    ensures
        r is Some <==> n <= MAX_NANOS,
        r matches Some((s, sub)) ==> s as int * NANOS_PER_SEC as int + sub as int == n as int
            && sub < NANOS_PER_SEC,
)]
pub fn split_nanos(n: u128) -> Option<(u64, u32)> {
    let seconds = n / NANOS_PER_SEC;
    let sub = n % NANOS_PER_SEC;
    proof! {
        assert(seconds * NANOS_PER_SEC + sub == n && sub < NANOS_PER_SEC) by (nonlinear_arith)
            requires
                seconds == n / NANOS_PER_SEC,
                sub == n % NANOS_PER_SEC,
        {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
                n as int,
                NANOS_PER_SEC as int,
            );
        }
        assert(MAX_NANOS == u64::MAX as int * NANOS_PER_SEC + (NANOS_PER_SEC - 1));
        if seconds <= MAX_SECS {
            assert(n <= MAX_NANOS) by (nonlinear_arith)
                requires
                    n == seconds * NANOS_PER_SEC + sub,
                    seconds <= u64::MAX,
                    sub < NANOS_PER_SEC,
                    MAX_NANOS == u64::MAX * NANOS_PER_SEC + (NANOS_PER_SEC - 1),
            ;
        } else {
            assert(n > MAX_NANOS) by (nonlinear_arith)
                requires
                    n == seconds * NANOS_PER_SEC + sub,
                    seconds >= u64::MAX + 1,
                    MAX_NANOS == u64::MAX * NANOS_PER_SEC + (NANOS_PER_SEC - 1),
            ;
        }
    }
    if seconds > MAX_SECS {
        None
    } else {
        Some((seconds as u64, sub as u32))
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The smaller of `a` and `b`.
pub open spec fn min(a: int, b: int) -> int {
    if a <= b {
        a
    } else {
        b
    }
}

/// `a + b` nanoseconds, at most the longest `Duration`: what
/// `Duration::saturating_add` gives.
pub open spec fn capped_sum(a: int, b: int) -> int {
    min(a + b, MAX_NANOS as int)
}

/// `a * k` nanoseconds, at most the longest `Duration`: what
/// `Duration::saturating_mul` gives.
pub open spec fn capped_product(a: int, k: int) -> int {
    min(a * k, MAX_NANOS as int)
}

/// How far from now a deadline `limit` nanoseconds away is set: the limit,
/// at most [`FAR_NANOS`].
pub open spec fn horizon_of(limit: int) -> int {
    min(limit, FAR_NANOS as int)
}

/// `q = n / k` is the largest multiple count under `n`: `q * k <= n <
/// (q + 1) * k`.
proof fn lemma_quotient_bounds(n: int, k: int)
    requires
        n >= 0,
        k >= 1,
    ensures
        (n / k) * k <= n < (n / k + 1) * k,
{
    assert((n / k) * k + n % k == n && 0 <= n % k < k) by (nonlinear_arith)
        requires
            k >= 1,
    {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, k);
    }
    assert((n / k + 1) * k == (n / k) * k + k) by (nonlinear_arith);
}

/// Each of them is monotone: a longer timeout never gives a shorter sum, a
/// shorter product or a nearer deadline.
pub proof fn lemma_monotone(a: int, b: int, c: int, k: int)
    requires
        0 <= a <= b,
        c >= 0,
        k >= 0,
    ensures
        capped_sum(a, c) <= capped_sum(b, c),
        capped_sum(c, a) <= capped_sum(c, b),
        capped_product(a, k) <= capped_product(b, k),
        horizon_of(a) <= horizon_of(b),
{
    assert(a * k <= b * k) by (nonlinear_arith)
        requires
            a <= b,
            k >= 0,
    ;
}

} // verus!

/// `d` in nanoseconds: at most [`MAX_NANOS`].
#[must_use]
pub fn nanos(d: Duration) -> u128 {
    d.as_nanos()
}

/// The `Duration` of `n` nanoseconds, `Duration::MAX` past it: the inverse
/// of [`nanos`] on every value it gives.
#[must_use]
pub fn duration(n: u128) -> Duration {
    // The split is proved ([`split_nanos`]); below a second's nanoseconds,
    // `Duration::new` carries nothing, so it cannot panic.
    match split_nanos(n) {
        Some((seconds, sub)) => Duration::new(seconds, sub),
        None => Duration::MAX,
    }
}

/// `a + b`, `Duration::MAX` when it does not fit ([`sum_nanos`]).
#[must_use]
pub fn sum(a: Duration, b: Duration) -> Duration {
    duration(sum_nanos(nanos(a), nanos(b)))
}

/// `a * k`, `Duration::MAX` when it does not fit ([`times_nanos`]).
#[must_use]
pub fn times(a: Duration, k: u32) -> Duration {
    duration(times_nanos(nanos(a), k))
}

/// How far from now a deadline *limit* away is set: *limit*, at most 30
/// years ([`horizon_nanos`]).
#[must_use]
pub fn horizon(limit: Duration) -> Duration {
    duration(horizon_nanos(nanos(limit)))
}

/// The instant *limit* from now ([`deadline_from`]).
#[must_use]
pub fn deadline_after(limit: Duration) -> tokio::time::Instant {
    deadline_from(tokio::time::Instant::now(), limit)
}

/// The instant *limit* after *now*, at most 30 years after it
/// ([`horizon`]). A limit too long for the clock (a `--timeout 1e300`, an
/// SDK caller's `Duration::MAX`) has no deadline but the far future, never a
/// panic on the overflow; and a longer limit never sets an earlier deadline.
#[must_use]
pub fn deadline_from(now: tokio::time::Instant, limit: Duration) -> tokio::time::Instant {
    // A clock 30 years from its end does not exist: `now` is never taken.
    now.checked_add(horizon(limit)).unwrap_or(now)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_constants_are_the_durations_they_name() {
        assert_eq!(nanos(Duration::MAX), MAX_NANOS);
        assert_eq!(duration(FAR_NANOS), Duration::from_hours(24 * 365 * 30));
        assert_eq!(duration(MAX_NANOS), Duration::MAX);
        assert_eq!(duration(u128::MAX), Duration::MAX);
    }

    /// The edge round-trips, and the kernels are `Duration`'s saturating
    /// arithmetic.
    #[test]
    fn the_kernels_are_durations_saturating_arithmetic() {
        let values = [
            Duration::ZERO,
            Duration::from_nanos(1),
            Duration::from_millis(1500),
            Duration::from_secs(120),
            Duration::from_hours(24 * 365 * 100),
            Duration::new(u64::MAX, 0),
            Duration::MAX,
        ];
        for a in values {
            assert_eq!(duration(nanos(a)), a);
            for b in values {
                assert_eq!(sum(a, b), a.saturating_add(b), "{a:?} + {b:?}");
            }
            for k in [0, 1, 2, 4, u32::MAX] {
                assert_eq!(times(a, k), a.saturating_mul(k), "{a:?} * {k}");
            }
            assert_eq!(horizon(a), a.min(Duration::from_hours(24 * 365 * 30)));
        }
    }

    /// A longer timeout never sets an earlier deadline: a timeout past the
    /// clock's range (`Duration::MAX`) is no sooner than one of 100 years
    /// that fits it (#2663).
    #[test]
    fn a_longer_timeout_never_sets_an_earlier_deadline() {
        let now = tokio::time::Instant::now();
        let century = Duration::from_hours(24 * 365 * 100);
        let limits = [
            Duration::ZERO,
            Duration::from_secs(30),
            Duration::from_hours(24 * 365 * 30),
            century,
            Duration::MAX,
        ];
        for pair in limits.windows(2) {
            assert!(
                deadline_from(now, pair[0]) <= deadline_from(now, pair[1]),
                "{:?} then {:?}",
                pair[0],
                pair[1]
            );
        }
        assert_eq!(
            deadline_from(now, Duration::from_secs(30)),
            now + Duration::from_secs(30)
        );
    }
}
