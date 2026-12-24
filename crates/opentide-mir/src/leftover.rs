//! What a division leaves, of numbers of any size (specs/mir.md, "Functions").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
use opentide_semantics::words::Whole;

use crate::big::Big;
use crate::nearest::divided;
use crate::ratio::Signed;
#[cfg(verus_keep_ghost)]
use crate::ratio::signed_of;
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_grows;

verus! {

/// What is left of a quotient and a rest below the divisor.
proof fn lemma_left(n: int, d: int, q: int, rest: int)
    requires
        0 <= rest < d,
        n == q * d + rest,
    ensures
        n % d == rest,
        n / d == q,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, d, q, rest);
}

/// What a divisor leaves of what a multiple of it leaves.
proof fn lemma_twice(n: int, d: int, many: int)
    requires
        d > 0,
        many > 0,
    ensures
        (n % (d * many)) % d == n % d,
{
    vstd::arithmetic::div_mod::lemma_mod_mod(n, d, many);
}

} // verus!

/// What a division of whole numbers leaves.
#[verus_spec(r =>
    requires
        d.is() > 0,
    ensures
        r.is() == n.is() as int % d.is() as int,
        r.is() < d.is(),
    decreases n.is() - d.is(),
)]
pub(crate) fn remainder(n: &Big, d: &Big) -> Big {
    let more = d.doubled(64);
    proof! {
        lemma_grows(1, 64);
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        let (by, many) = (d.is(), two_to(64));
        assert(by * many > by) by (nonlinear_arith) requires by > 0, many >= 2;
    }
    if matches!(n.cmp(&more), Ordering::Less) {
        let (_whole, rest) = divided(n, d, 64);
        proof! { lemma_left(n.is() as int, d.is() as int, _whole as int, rest.is() as int); }
        return rest;
    }
    let most = remainder(n, &more);
    let (_whole, rest) = divided(&most, d, 64);
    proof! {
        lemma_left(most.is() as int, d.is() as int, _whole as int, rest.is() as int);
        lemma_twice(n.is() as int, d.is() as int, two_to(64) as int);
    }
    rest
}

verus! {

/// The whole quotient of two numbers, the second not 0.
pub open(crate) spec fn whole_of(n: int, m: int, how: Whole) -> int {
    let (n, d) = if m < 0 {
        (-n, -m)
    } else {
        (n, m)
    };
    if how is Floor {
        formal::down(n, d)
    } else {
        formal::towards_zero(n, d)
    }
}

/// What it leaves, from the sizes of the two.
proof fn lemma_whole(n: int, m: int, size: int, by: int, how: Whole)
    requires
        by > 0,
        size >= 0,
        n == size || n == -size,
        m == by || m == -by,
    ensures
        ({
            let rest = size % by;
            &&& 0 <= rest < by
            &&& n - whole_of(n, m, how) * m == if how is Floor && rest != 0 && (n < 0) != (m < 0) {
                if m < 0 {
                    -(by - rest)
                } else {
                    by - rest
                }
            } else if n < 0 {
                -rest
            } else {
                rest
            }
        }),
{
    let (q, rest) = (size / by, size % by);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(size, by);
    vstd::arithmetic::div_mod::lemma_mod_bound(size, by);
    assert(size == q * by + rest) by (nonlinear_arith)
        requires
            size == by * q + rest,
    ;
    assert((-q) * by == -(q * by) && (-q - 1) * by == -(q * by) - by && q * (-by) == -(q * by) && (
    -q) * (-by) == q * by && (-q - 1) * (-by) == q * by + by) by (nonlinear_arith);
    if rest == 0 {
        lemma_left(-size, by, -q, 0);
    } else {
        lemma_left(-size, by, -q - 1, by - rest);
    }
}

} // verus!

/// What a division leaves, of numbers with a sign.
#[verus_spec(r =>
    requires
        signed_of(*m) != 0,
    ensures
        signed_of(r) == signed_of(*n) - whole_of(signed_of(*n), signed_of(*m), how) * signed_of(*m),
)]
pub(crate) fn leftover(n: &Signed, m: &Signed, how: Whole) -> Signed {
    let rest = remainder(&n.size, &m.size);
    proof! {
        lemma_whole(signed_of(*n), signed_of(*m), n.size.is() as int, m.size.is() as int, how);
    }
    let (below, by_below) = (n.is_below(), m.is_below());
    if matches!(how, Whole::Floor)
        && below != by_below
        && !matches!(rest.cmp(&Big::of(0)), Ordering::Equal)
    {
        return Signed {
            minus: by_below,
            size: m.size.minus(&rest),
        };
    }
    Signed {
        minus: below,
        size: rest,
    }
}
