//! The logarithm to the base e, between two fractions (specs/mir.md, "Roots,
//! logarithms and angles").
//!
//! It is guessed, and the guess is checked: a number a little less than it and
//! one a little greater are at most and at least the logarithm when e to their
//! powers (`crate::limit`) lies on the two sides of what it is taken of. No
//! proof rests on the guess.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{above_exp, below_exp, natural, over, raised};
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{lemma_over, lemma_product, lemma_quotient};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::big::Big;
use crate::bounds::{Bounds, whole_part};
#[cfg(verus_keep_ghost)]
use crate::bounds::{MOST_BITS, around};
use crate::limit::{MOST_LONG, bits_of, climbed, long};
#[cfg(verus_keep_ghost)]
use crate::limit::{lemma_no_power, lemma_turned_over, lemma_whole};
use crate::ratio::{Ratio, Signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// 2^64 times the logarithm of 2, for a guess.
#[verus_verify]
const LOG_OF_TWO: u128 = 0xb172_17f7_d1cf_79ab;

/// Two numbers around the logarithm of one above 1, in units of 2^-places.
#[verus_verify]
pub(crate) struct Log {
    /// The one at most it, above 0.
    pub low: Big,
    /// The one at least it.
    pub high: Big,
    /// Their units.
    pub places: u32,
}

verus! {

/// Whether they lie around the logarithm of a number.
pub open(crate) spec fn is_log(of: Log, x: real) -> bool {
    let t = two_to(of.places as nat) as int;
    &&& of.low.is() > 0 && of.high.is() > 0
    &&& above_exp(over(of.low.is() as int, t), x)
    &&& below_exp(over(of.high.is() as int, t), x)
}

/// What the check says: a fraction beside another.
proof fn lemma_checked(c: real, n: int, d: int, r: int, t: int)
    requires
        n > 0,
        d > 0,
        r > 0,
        t > 0,
    ensures
        n * r >= d * t && above_exp(c, over(t, r)) ==> above_exp(c, over(n, d)),
        n * t <= d * r && below_exp(c, over(r, t)) ==> below_exp(c, over(n, d)),
{
    let x = over(n, d);
    if n * r >= d * t && above_exp(c, over(t, r)) {
        lemma_over(t, r, n, d);
        let y = over(t, r);
        assert(t * d == d * t) by (nonlinear_arith);
        let m = choose|m: nat|
            m > 0 && m as real - c > 0real && y * #[trigger] raised(1real - c / m as real, m)
                >= 1real;
        let p = raised(1real - c / m as real, m);
        lemma_over(0, 1, t, r);
        assert(over(0, 1) == 0real);
        assert(x * p >= 1real) by (nonlinear_arith)
            requires
                y * p >= 1real,
                x >= y,
                y >= 0real,
        ;
    }
    if n * t <= d * r && below_exp(c, over(r, t)) {
        lemma_over(n, d, r, t);
        assert(d * r == r * d) by (nonlinear_arith);
        let y = over(r, t);
        let m = choose|m: nat|
            m > 0 && m as real + c > 0real && y <= #[trigger] raised(1real + c / m as real, m);
        assert(x <= raised(1real + c / m as real, m));
    }
}

/// A fraction turned over.
pub(crate) proof fn lemma_over_turned(n: int, d: int)
    requires
        n > 0,
        d > 0,
    ensures
        over(n, d) > 0real,
        1real / over(n, d) == over(d, n),
        1real / over(d, n) == over(n, d),
{
    lemma_over(n, d, 0, 1);
    lemma_over(d, n, 0, 1);
    let (a, b, x, y) = (over(n, d), over(d, n), n as real, d as real);
    assert(a > 0real && b > 0real && a * b == 1real) by (nonlinear_arith)
        requires
            a * y == x,
            b * x == y,
            x > 0real,
            y > 0real,
    ;
    lemma_quotient(1real, a);
    lemma_quotient(1real, b);
    opentide_semantics::powers::lemma_equal(1real / a, b, a);
    opentide_semantics::powers::lemma_equal(1real / b, a, b);
}

} // verus!

/// Around the logarithm of `n / d`, to so many bits; nothing when that is not
/// above 1, or the guess was not good enough.
#[verus_spec(r =>
    requires
        d.is() > 0,
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some(r) ==> is_log(r, over(n.is() as int, d.is() as int)),
)]
fn log_above(n: &Big, d: &Big, bits: u32) -> Option<Log> {
    let guess = guessed(n, d, bits)?;
    let (times, keep) = steps(&guess, bits + 4);
    let one = Big::of(1).doubled(guess.places);
    let width = guess.of.halved(bits).0.plus(&Big::of(1));
    let low = less(&guess.of, &width);
    let high = guess.of.plus(&width);
    let none = Big::of(0);
    if matches!(low.cmp(&none), Ordering::Equal) || matches!(n.cmp(&none), Ordering::Equal) {
        return None;
    }
    proof! {
        lemma_two_to(guess.places as nat, 0);
        assert(1 * two_to(guess.places as nat) == two_to(guess.places as nat));
    }
    let (falling, least) = climbed(&low, &one, true, times, keep)?;
    let (rising, most) = climbed(&high, &one, false, times, keep)?;
    if matches!(n.times(&falling).cmp(&d.doubled(least)), Ordering::Less)
        || matches!(n.doubled(most).cmp(&d.times(&rising)), Ordering::Greater)
    {
        return None;
    }
    proof! {
        let (t, u) = (two_to(least as nat) as int, two_to(most as nat) as int);
        let s = two_to(guess.places as nat) as int;
        lemma_two_to(least as nat, 0);
        lemma_two_to(most as nat, 0);
        lemma_checked(over(low.is() as int, s), n.is() as int, d.is() as int, falling.is() as int, t);
        lemma_checked(over(high.is() as int, s), n.is() as int, d.is() as int, rising.is() as int, u);
        assert(--over(low.is() as int, s) == over(low.is() as int, s));
        let x = over(n.is() as int, d.is() as int);
        assert(above_exp(over(low.is() as int, s), x));
        assert(below_exp(over(high.is() as int, s), x));
    }
    Some(Log {
        low,
        high,
        places: guess.places,
    })
}

/// A guess of a logarithm.
#[verus_verify]
struct Guess {
    /// The number.
    of: Big,
    /// Its units: 2^-places.
    places: u32,
    /// How many zeros follow its point, or fewer by one or two.
    zeros: u32,
}

/// What is left of a number without another, or 0.
#[verus_spec(r =>
    ensures
        r.is() == if a.is() >= b.is() { a.is() - b.is() } else { 0 },
)]
fn less(a: &Big, b: &Big) -> Big {
    if matches!(a.cmp(b), Ordering::Less) {
        Big::of(0)
    } else {
        a.minus(b)
    }
}

/// How often to square, and how many bits to keep, for so many bits of a guess:
/// a choice that no proof rests on.
#[verus_spec(r =>
    requires
        need <= 3 * MOST_BITS,
        of.zeros <= MOST_LONG,
    ensures
        r.0 <= r.1 <= 2 * MOST_LONG,
)]
fn steps(of: &Guess, need: u32) -> (u32, u32) {
    let whole = of.of.halved(of.places).0;
    let whole = if long(&whole) > 12 {
        0xfff
    } else {
        whole.digit(0) % 0x1000
    };
    // The two powers are apart by c^2/n, which is to be less than c 2^-need.
    let k = (need + bits_of(whole) + 2).saturating_sub(of.zeros) + 1;
    (k, (k + need + of.zeros + 8).min(MOST_LONG).max(k))
}

/// A quotient of at most 1 in units of 2^-places, or one or two units off:
/// for a guess, no proof rests on it. 0 where the divisor is 0.
#[verus_spec(r =>
    ensures
        b.is() == 0 ==> r.is() == 0,
)]
fn share(a: &Big, b: &Big, places: u32) -> Big {
    let far = long(b).saturating_sub(places.min(MOST_LONG) + 8);
    let (above, below) = (a.halved(far).0, b.halved(far).0);
    if matches!(below.cmp(&Big::of(0)), Ordering::Equal) {
        return Big::of(0);
    }
    proof! {
        lemma_two_to(far as nat, 0);
        assert(b.is() > 0) by (nonlinear_arith)
            requires below.is() * two_to(far as nat) <= b.is(), below.is() > 0, two_to(far as nat) >= 1;
    }
    whole_part(&above.doubled(places), &below).0
}

/// The logarithm of `n / d` to some more than so many bits; nothing when it is
/// not above 1.
#[verus_spec(r =>
    requires
        d.is() > 0,
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some(r) ==> r.zeros <= MOST_LONG,
)]
fn guessed(n: &Big, d: &Big, bits: u32) -> Option<Guess> {
    if !matches!(n.cmp(d), Ordering::Greater) {
        return None;
    }
    // x = 2^twice m, with m near 1, and no 2 where x is near 1.
    let zeros = long(d).saturating_sub(long(&n.minus(d)));
    let twice = if zeros > 0 {
        0
    } else {
        long(n).saturating_sub(long(d))
    };
    let places = bits + zeros + 10;
    let near = d.doubled(twice);
    let rest = less(&near, n).plus(&less(n, &near));
    // log m = 2 (z + z^3/3 + ..), where z = (m - 1)/(m + 1)
    let z = share(&rest, &n.plus(&near), places);
    let cube = z.times(&z).halved(places).0.times(&z).halved(places).0;
    let part = z.plus(&whole_part(&cube, &Big::of(3)).0).doubled(1);
    let twos = Big::of(LOG_OF_TWO)
        .times_digit(twice, 0)
        .doubled(places)
        .halved(64)
        .0;
    let mut guess = Guess {
        of: if matches!(n.cmp(&near), Ordering::Less) {
            less(&twos, &part)
        } else {
            twos.plus(&part)
        },
        places,
        zeros,
    };
    // Each of Halley's steps triples the bits: c + 2 (x - e^c)/(x + e^c).
    let mut have: u32 = 9;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            9 <= have,
            bits <= 2 * MOST_BITS,
            d.is() > 0,
            guess.zeros == zeros <= MOST_LONG,
            guess.places == places == bits + zeros + 10,
        decreases if have < bits + 6 { bits + 6 - have } else { 0 },
    ))]
    while have < bits + 6 {
        have = (have * 3 + 3).min(bits + 6);
        let (times, keep) = steps(&guess, have);
        proof! {
            lemma_two_to(places as nat, 0);
            assert(1 * two_to(places as nat) == two_to(places as nat));
        }
        let (power, units) = climbed(&guess.of, &Big::of(1).doubled(places), false, times, keep)?;
        let (wanted, got) = (n.doubled(units), d.times(&power));
        let both = wanted.plus(&got);
        let up = share(&less(&wanted, &got), &both, places + 1);
        let down = share(&less(&got, &wanted), &both, places + 1);
        guess = Guess {
            of: less(&guess.of.plus(&up), &down),
            places,
            zeros,
        };
    }
    Some(guess)
}

/// Around the logarithm of a fraction above 0 that is not 1, or of the
/// fraction turned over where it is below 1.
#[verus_spec(r =>
    requires
        n.is() > 0,
        d.is() > 0,
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some(r) ==> is_log(r, if n.is() > d.is() {
            over(n.is() as int, d.is() as int)
        } else {
            over(d.is() as int, n.is() as int)
        }),
)]
pub(crate) fn log_size(n: &Big, d: &Big, bits: u32) -> Option<Log> {
    if matches!(n.cmp(d), Ordering::Greater) {
        log_above(n, d, bits)
    } else {
        log_above(d, n, bits)
    }
}

/// Around the logarithm of a fraction above 0.
#[verus_spec(r =>
    requires
        n.is() > 0,
        d.is() > 0,
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some(r) ==> around(r, natural(over(n.is() as int, d.is() as int))),
)]
pub(crate) fn log_of(n: &Big, d: &Big, bits: u32) -> Option<Bounds> {
    let order = n.cmp(d);
    if matches!(order, Ordering::Equal) {
        proof! {
            lemma_no_power();
            lemma_whole(0);
            lemma_whole(1);
            lemma_over(n.is() as int, d.is() as int, 1, 1);
        }
        return Some(Bounds {
            low: in_units(false, Big::of(0), 0),
            high: in_units(false, Big::of(0), 0),
        });
    }
    let Log { low, high, places } = log_size(n, d, bits)?;
    if matches!(order, Ordering::Greater) {
        return Some(Bounds {
            low: in_units(false, low, places),
            high: in_units(false, high, places),
        });
    }
    proof! {
        let t = two_to(places as nat) as int;
        let x = over(d.is() as int, n.is() as int);
        lemma_two_to(places as nat, 0);
        lemma_over_turned(d.is() as int, n.is() as int);
        lemma_turned_over(over(low.is() as int, t), x);
        lemma_turned_over(over(high.is() as int, t), x);
        crate::limit::lemma_opposite(low.is() as int, t);
        crate::limit::lemma_opposite(high.is() as int, t);
    }
    Some(Bounds {
        low: in_units(true, high, places),
        high: in_units(true, low, places),
    })
}

/// So many units of 2^-places as a fraction.
#[verus_spec(r =>
    ensures
        ratio_of(r) == (if minus { -(size.is() as int) } else { size.is() as int }, two_to(places as nat) as int),
        r.under.is() > 0,
)]
fn in_units(minus: bool, size: Big, places: u32) -> Ratio {
    proof! {
        lemma_two_to(places as nat, 0);
        assert(1 * two_to(places as nat) == two_to(places as nat));
    }
    Ratio {
        top: Signed { minus, size },
        under: Big::of(1).doubled(places),
    }
}
