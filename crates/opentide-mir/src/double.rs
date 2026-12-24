//! How doubles stand to each other and to whole numbers, exactly
//! (specs/mir.md, "Values").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, numbers, scaled, two_to};

#[cfg(verus_keep_ghost)]
use crate::rules::{lemma_cuts, lemma_grows, lemma_two_to};

verus! {

/// What an order is to the standard library.
pub open spec fn ordering(of: Order) -> Ordering {
    match of {
        Order::Before => Ordering::Less,
        Order::Tied => Ordering::Equal,
        Order::After => Ordering::Greater,
    }
}

/// So many times a power of 2.
pub open spec fn times(many: int, power: nat) -> int {
    many * two_to(power)
}

/// A double's size: a whole number of 53 bits at most, times a power of 2; and
/// of 53 when that power is not 0.
pub open spec fn is_size(digits: u64, power: nat) -> bool {
    &&& digits < 0x20_0000_0000_0000
    &&& power > 0 ==> digits >= 0x10_0000_0000_0000
}

/// Of two sizes the one with the greater power is greater.
proof fn lemma_sizes(a: u64, p: nat, b: u64, q: nat)
    requires
        is_size(a, p),
        is_size(b, q),
        p < q,
    ensures
        times(a as int, p) < times(b as int, q),
{
    lemma_grows(p + 1, q);
    lemma_grows(0, p);
    let (x, y) = (two_to(p) as int, two_to(q) as int);
    assert(two_to(p + 1) == 2 * two_to(p));
    assert(a * x < b * y) by (nonlinear_arith)
        requires
            0 <= a < 0x20_0000_0000_0000,
            b >= 0x10_0000_0000_0000,
            x >= 1,
            y >= 2 * x,
    ;
}

/// Two numbers stand as they do times a power of 2.
pub(crate) proof fn lemma_times(a: int, b: int, power: nat)
    ensures
        numbers(times(a, power), times(b, power)) == numbers(a, b),
{
    lemma_grows(0, power);
    let x = two_to(power) as int;
    assert(a < b <==> a * x < b * x) by (nonlinear_arith)
        requires
            x >= 1,
    ;
    assert(a == b <==> a * x == b * x) by (nonlinear_arith)
        requires
            x >= 1,
    ;
}

/// A power of 2 in two steps.
proof fn lemma_steps(many: int, p: nat, q: nat)
    ensures
        times(times(many, p), q) == times(many, p + q),
{
    lemma_two_to(p, q);
    let (x, y) = (two_to(p) as int, two_to(q) as int);
    assert(many * x * y == many * (x * y)) by (nonlinear_arith);
}

} // verus!

/// A double's sign, the digits of its size and their power of 2.
#[verus_spec(r =>
    ensures
        is_size(r.1, r.2 as nat),
        r.2 <= 2046,
        scaled(bits) == if r.0 { -times(r.1 as int, r.2 as nat) } else { times(r.1 as int, r.2 as nat) },
)]
pub(crate) fn taken_apart(bits: u64) -> (bool, u64, u32) {
    let minus = bits / 0x8000_0000_0000_0000 != 0;
    let power = bits / 0x10_0000_0000_0000 % 2048;
    let digits = bits % 0x10_0000_0000_0000;
    proof! {
        lemma_cuts();
        assert(two_to(0) == 1);
    }
    if power == 0 {
        (minus, digits, 0)
    } else {
        #[expect(clippy::cast_possible_truncation, reason = "at most 2046")]
        (minus, 0x10_0000_0000_0000 + digits, (power - 1) as u32)
    }
}

/// How two sizes stand.
#[verus_spec(r =>
    requires
        is_size(a, p as nat),
        is_size(b, q as nat),
    ensures
        r == ordering(numbers(times(a as int, p as nat), times(b as int, q as nat))),
)]
fn sizes(a: u64, p: u32, b: u64, q: u32) -> Ordering {
    match p.cmp(&q) {
        Ordering::Less => {
            proof! { lemma_sizes(a, p as nat, b, q as nat); }
            Ordering::Less
        }
        Ordering::Greater => {
            proof! { lemma_sizes(b, q as nat, a, p as nat); }
            Ordering::Greater
        }
        Ordering::Equal => {
            proof! { lemma_times(a as int, b as int, p as nat); }
            a.cmp(&b)
        }
    }
}

/// How two whole numbers stand.
#[verus_spec(r =>
    ensures
        r == ordering(numbers(a as int, b as int)),
)]
pub(crate) fn wholes(a: u128, b: u128) -> Ordering {
    a.cmp(&b)
}

/// How two signed ones do.
#[verus_spec(r =>
    ensures
        r == ordering(numbers(a as int, b as int)),
)]
pub(crate) fn signed(a: i64, b: i64) -> Ordering {
    a.cmp(&b)
}

/// A number doubled so many times.
#[verus_spec(r =>
    requires
        many <= 0x8000_0000_0000_0000,
        power <= 64,
    ensures
        r == times(many as int, power as nat),
)]
fn doubled(many: u64, power: u32) -> u128 {
    let mut all = u128::from(many);
    let mut done: u32 = 0;
    proof! {
        lemma_cuts();
        lemma_two_to(63, 64);
        lemma_two_to(32, 32);
        assert(two_to(0) == 1);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            done <= power <= 64,
            many <= 0x8000_0000_0000_0000,
            two_to(64) == 0x1_0000_0000_0000_0000,
            all == times(many as int, done as nat),
        decreases power - done,
    ))]
    while done < power {
        proof! {
            lemma_steps(many as int, done as nat, 1);
            assert(two_to(1) == 2) by { reveal_with_fuel(two_to, 2); }
            lemma_grows(done as nat + 1, 64);
            assert(times(many as int, done as nat + 1) <= 0x8000_0000_0000_0000 * 0x1_0000_0000_0000_0000) by (nonlinear_arith)
                requires
                    times(many as int, done as nat + 1) == many * two_to(done as nat + 1),
                    many <= 0x8000_0000_0000_0000,
                    two_to(done as nat + 1) <= 0x1_0000_0000_0000_0000,
            ;
        }
        all *= 2;
        done += 1;
    }
    all
}

/// How a whole number stands to a size, both above 0.
#[verus_spec(r =>
    requires
        many <= 0x8000_0000_0000_0000,
        is_size(digits, power as nat),
    ensures
        r == ordering(numbers(times(many as int, 1074), times(digits as int, power as nat))),
)]
fn whole_to_size(many: u64, digits: u64, power: u32) -> Ordering {
    proof! {
        lemma_cuts();
        assert(two_to(64) == 0x1_0000_0000_0000_0000) by { lemma_two_to(32, 32); }
    }
    if power >= 1074 {
        let more = power - 1074;
        proof! {
            lemma_steps(digits as int, more as nat, 1074);
            lemma_times(many as int, times(digits as int, more as nat), 1074);
        }
        if more > 64 {
            proof! {
                lemma_grows(64, more as nat);
                assert(times(digits as int, more as nat) > many) by (nonlinear_arith)
                    requires
                        times(digits as int, more as nat) == digits * two_to(more as nat),
                        two_to(more as nat) >= 0x1_0000_0000_0000_0000,
                        digits >= 1,
                        many <= 0x8000_0000_0000_0000,
                ;
            }
            return Ordering::Less;
        }
        wholes(u128::from(many), doubled(digits, more))
    } else {
        let more = 1074 - power;
        proof! {
            lemma_steps(many as int, more as nat, power as nat);
            lemma_times(times(many as int, more as nat), digits as int, power as nat);
        }
        if more > 64 {
            proof! {
                lemma_grows(64, more as nat);
                assert(many > 0 ==> times(many as int, more as nat) > digits) by (nonlinear_arith)
                    requires
                        times(many as int, more as nat) == many * two_to(more as nat),
                        two_to(more as nat) >= 0x1_0000_0000_0000_0000,
                        digits < 0x20_0000_0000_0000,
                ;
                lemma_sign(many, more as nat);
            }
            if many > 0 {
                Ordering::Greater
            } else {
                wholes(0, u128::from(digits))
            }
        } else {
            wholes(doubled(many, more), u128::from(digits))
        }
    }
}

/// An order turned round.
#[verus_spec(r =>
    ensures
        forall|a: int, b: int| of == ordering(numbers(a, b)) ==> r == #[trigger] ordering(numbers(-a, -b)),
        forall|a: int, b: int| of == ordering(numbers(a, b)) ==> r == #[trigger] ordering(numbers(b, a)),
)]
pub(crate) fn turned(of: Ordering) -> Ordering {
    match of {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

/// How two doubles stand: `-0.0` is `0.0`.
#[verus_spec(r =>
    ensures
        r == ordering(numbers(scaled(a), scaled(b))),
)]
pub(crate) fn doubles(a: u64, b: u64) -> Ordering {
    let ((minus, digits, power), (other_minus, other_digits, other_power)) =
        (taken_apart(a), taken_apart(b));
    let size = sizes(digits, power, other_digits, other_power);
    proof! {
        lemma_sign(digits, power as nat);
        lemma_sign(other_digits, other_power as nat);
    }
    if minus == other_minus {
        if minus { turned(size) } else { size }
    } else if digits == 0 && other_digits == 0 {
        Ordering::Equal
    } else if minus {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

verus! {

/// No size is below 0, and only 0 is 0.
proof fn lemma_sign(digits: u64, power: nat)
    ensures
        times(digits as int, power) >= 0,
        times(digits as int, power) == 0 <==> digits == 0,
{
    lemma_grows(0, power);
    let x = two_to(power) as int;
    assert(digits * x >= 0 && (digits * x == 0 <==> digits == 0)) by (nonlinear_arith)
        requires
            x >= 1,
            digits >= 0,
    ;
}

} // verus!

/// How a whole number stands to a double.
#[verus_spec(r =>
    ensures
        r == ordering(numbers(n * two_to(1074), scaled(bits))),
)]
pub(crate) fn whole_to_double(n: i64, bits: u64) -> Ordering {
    let (minus, digits, power) = taken_apart(bits);
    let below = n < 0;
    #[expect(clippy::cast_sign_loss, reason = "neither is below 0")]
    let many = if below {
        (-(n + 1)) as u64 + 1
    } else {
        n as u64
    };
    let size = whole_to_size(many, digits, power);
    proof! {
        lemma_sign(digits, power as nat);
        lemma_sign(many, 1074);
        assert(n * two_to(1074) == if below { -times(many as int, 1074) } else { times(many as int, 1074) })
            by (nonlinear_arith)
            requires
                many == if below { -n } else { n as int },
                times(many as int, 1074) == many * two_to(1074),
        ;
    }
    if below == minus {
        if minus { turned(size) } else { size }
    } else if many == 0 && digits == 0 {
        Ordering::Equal
    } else if below {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}
