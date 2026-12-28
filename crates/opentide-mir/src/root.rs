//! The square root of a fraction, rounded once (specs/mir.md, "Roots,
//! logarithms and angles").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::apart::lemma_root_apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{self as formal, RealFunction, over, real_function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::is_apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{lemma_equal, lemma_over, lemma_product};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use std::cmp::Ordering;

use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::bounds::around;
use crate::bounds::{Bounds, FIRST_BITS, MOST_BITS, Unsettled, settled, whole_part};
use crate::ratio::{Ratio, Signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// The greatest whole number whose square is at most another, and whether the
/// square is less; nothing for a number of more than two million bits.
#[verus_spec(r =>
    ensures
        r matches Some((root, more)) ==> {
            &&& root.is() * root.is() <= of.is() < (root.is() + 1) * (root.is() + 1)
            &&& more == (of.is() != root.is() * root.is())
        },
)]
pub(crate) fn whole_root(of: &Big) -> Option<(Big, bool)> {
    // The root bit by bit, the highest first, and what its square leaves.
    let mut root = Big::of(0);
    let mut rest = of.again();
    let mut i = bits_of_root(of)?;
    proof_decl! { let ghost all = of.is(); }
    proof! {
        let t = two_to(i as nat);
        assert((0 + t) * (0 + t) == t * t);
        assert(0 * 0 == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < 0x4000_0000,
            all == root.is() * root.is() + rest.is(),
            all < (root.is() + two_to(i as nat)) * (root.is() + two_to(i as nat)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        // (s + t)^2 - s^2, for the next bit t
        let more = root.doubled(i + 1).plus(&Big::of(1).doubled(2 * i));
        proof! {
            let (s, t) = (root.is(), two_to(i as nat));
            lemma_two_to(i as nat, i as nat);
            assert(1 * two_to(2 * i as nat) == t * t);
            assert(two_to(i as nat + 1) == 2 * t);
            assert((s + t) * (s + t) == s * s + s * (2 * t) + t * t) by (nonlinear_arith);
            assert(s + 2 * t == (s + t) + t);
        }
        if !matches!(rest.cmp(&more), Ordering::Less) {
            rest = rest.minus(&more);
            proof! { assert(1 * two_to(i as nat) == two_to(i as nat)); }
            root = root.plus(&Big::of(1).doubled(i));
        }
    }
    proof! { assert(two_to(0) == 1); }
    let more = !matches!(rest.cmp(&Big::of(0)), Ordering::Equal);
    Some((root, more))
}

/// How many bits a root has at most, for a number of a usual size.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> r < 0x4000_0000 && of.is() < two_to(r as nat) * two_to(r as nat),
)]
fn bits_of_root(of: &Big) -> Option<u32> {
    let many = of.length();
    if many > 0x1_0000 {
        return None;
    }
    #[expect(clippy::cast_possible_truncation, reason = "it is small")]
    let bits = many as u32 * 16;
    proof! {
        lemma_two_to(bits as nat, bits as nat);
        assert(1 * two_to(2 * bits as nat) == two_to(2 * bits as nat));
    }
    if matches!(of.cmp(&Big::of(1).doubled(2 * bits)), Ordering::Less) {
        Some(bits)
    } else {
        None
    }
}

verus! {

/// The bounds of a root, from the greatest whole number whose square is at
/// most a number in units of 4^-m.
proof fn lemma_between(n: int, d: int, m: nat, whole: int, s: int, exact: bool)
    requires
        n >= 0,
        d > 0,
        s >= 0,
        whole * d <= (n * two_to(2 * m)) < (whole + 1) * d,
        s * s <= whole < (s + 1) * (s + 1),
        exact ==> whole * d == n * two_to(2 * m) && s * s == whole,
    ensures
        two_to(m) > 0,
        (formal::root(over(n, d)).below)(over(s, two_to(m) as int)),
        (formal::root(over(n, d)).above)(over(s + 1, two_to(m) as int)),
        exact ==> (formal::root(over(n, d)).above)(over(s, two_to(m) as int)),
{
    let t = two_to(m) as int;
    lemma_two_to(m, m);
    let tt = t * t;
    let all = n * tt;
    assert((s * s) * d <= all) by (nonlinear_arith)
        requires
            s * s <= whole,
            whole * d <= all,
            d > 0,
    ;
    assert(all <= ((s + 1) * (s + 1)) * d) by (nonlinear_arith)
        requires
            whole + 1 <= (s + 1) * (s + 1),
            all < (whole + 1) * d,
            d > 0,
    ;
    lemma_square(n, d, s, t);
    lemma_square(n, d, s + 1, t);
}

/// How the square of one fraction and another stand.
proof fn lemma_square(n: int, d: int, s: int, t: int)
    requires
        d > 0,
        s >= 0,
        t > 0,
    ensures
        over(s, t) >= 0real,
        (s * s) * d <= n * (t * t) ==> over(s, t) * over(s, t) <= over(n, d),
        (s * s) * d >= n * (t * t) ==> over(s, t) * over(s, t) >= over(n, d),
{
    let a = over(s, t);
    lemma_over(s, t, 0, 1);
    lemma_over(0, 1, s, t);
    assert(over(0, 1) == 0real);
    assert(t * t > 0) by (nonlinear_arith)
        requires
            t > 0,
    ;
    lemma_product(s, s);
    lemma_product(t, t);
    lemma_over(s * s, t * t, n, d);
    lemma_over(n, d, s * s, t * t);
    let (b, x, y) = (over(s * s, t * t), s as real, t as real);
    assert(a * a == b) by {
        assert((a * a) * (y * y) == b * (y * y)) by (nonlinear_arith)
            requires
                a * y == x,
                b * (y * y) == x * x,
        ;
        assert(y * y > 0real) by (nonlinear_arith)
            requires
                y > 0real,
        ;
        lemma_equal(a * a, b, y * y);
    }
}

} // verus!

/// The square root of a fraction: the double nearest to it, or `None` below 0;
/// `Unsettled` when `MOST_BITS` do not settle it.
#[verus_spec(r =>
    requires
        of.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Sqrt, ratio_of(*of), y),
)]
pub(crate) fn root(of: &Ratio) -> Result<Option<u64>, Unsettled> {
    proof_decl! { let ghost (n, d) = (signed_of(of.top), of.under.is() as int); }
    proof! {
        reveal(real_function);
        lemma_over(n, d, 0, 1);
        lemma_over(0, 1, n, d);
        assert(over(0, 1) == 0real);
        lemma_root_apart(over(n, d));
    }
    if of.top.is_below() {
        return Ok(None);
    }
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == of.top.size.is(),
            d == of.under.is() > 0,
            ratio_of(*of) == (n, d),
            over(n, d) >= 0real,
            is_apart(formal::root(over(n, d))),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        let Some(by) = bounds(&of.top.size, &of.under, bits) else {
            return Err(Unsettled);
        };
        if let Ok(r) = settled(&by) {
            proof! { reveal(real_function); }
            return Ok(r);
        }
        bits *= 2;
    }
    Err(Unsettled)
}

/// Bounds of the root of a fraction to so many bits, or a few more.
#[verus_spec(r =>
    requires
        d.is() > 0,
        bits <= MOST_BITS,
    ensures
        r matches Some(r) ==> around(r, formal::root(over(n.is() as int, d.is() as int))),
)]
fn bounds(n: &Big, d: &Big, bits: u32) -> Option<Bounds> {
    // In units of 2^-m, so that the root has as many bits.
    let (long, short) = (d.length(), n.length());
    if long > 0x1_0000 || short > 0x1_0000 {
        return None;
    }
    #[expect(clippy::cast_possible_truncation, reason = "both are small")]
    let m = (bits + 32 + long as u32 * 16).saturating_sub(short as u32 * 16);
    let (whole, some) = whole_part(&n.doubled(2 * m), d);
    let (root, more) = whole_root(&whole)?;
    let under = Big::of(1).doubled(m);
    let above = if some || more {
        root.plus(&Big::of(1))
    } else {
        root.again()
    };
    proof! {
        assert(1 * two_to(m as nat) == two_to(m as nat));
        lemma_between(n.is() as int, d.is() as int, m as nat, whole.is() as int, root.is() as int, !some && !more);
    }
    Some(Bounds {
        low: Ratio {
            top: Signed {
                minus: false,
                size: root,
            },
            under: under.again(),
        },
        high: Ratio {
            top: Signed {
                minus: false,
                size: above,
            },
            under,
        },
    })
}
