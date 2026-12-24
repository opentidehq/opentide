//! The widest grid a set of instants is on: what a cron rule's bins are cut to
//! ([`super::cron_bin`]).
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`): [`widest`] divides the
//! day and every edge, and every width that does divides it, so a bin starts and
//! ends each read and no wider one would. A bin that missed an edge would count a
//! run's events in its neighbour, a wrong count that looks right. A normal build
//! erases the specs and proofs.

use vstd::prelude::*;

/// The widest width that divides `day` and every one of `edges`: their greatest
/// common divisor, at most `day` and never 0.
#[verus_spec(r =>
    requires
        day > 0,
    ensures
        0 < r <= day,
        on_grid(day, edges@, r as int),
        forall|d: int| d > 0 && #[trigger] on_grid(day, edges@, d) ==> r as int % d == 0,
)]
pub(super) fn widest(day: u64, edges: &[u64]) -> u64 {
    let mut width = day;
    let mut next = 0;
    proof! {
        vstd::arithmetic::div_mod::lemma_mod_self_0(day as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= edges@.len(),
            0 < width <= day,
            on_grid(day, edges@.take(next as int), width as int),
            forall|d: int| d > 0 && #[trigger] on_grid(day, edges@.take(next as int), d)
                ==> width as int % d == 0,
        decreases edges@.len() - next,
    ))]
    while next < edges.len() {
        let narrowed = common(width, edges[next]);
        proof! {
            lemma_narrowed(day, edges@, next as int, width, narrowed);
        }
        width = narrowed;
        next += 1;
    }
    proof! {
        assert(edges@.take(next as int) =~= edges@);
    }
    width
}

/// The greatest common divisor of `a` and `b`, by Euclid's algorithm.
#[verus_spec(r =>
    requires
        a > 0,
    ensures
        0 < r <= a,
        a as int % r as int == 0,
        b as int % r as int == 0,
        forall|d: int| d > 0 && #[trigger] (a as int % d) == 0 && b as int % d == 0
            ==> r as int % d == 0,
    decreases b,
)]
fn common(a: u64, b: u64) -> u64 {
    if b == 0 {
        proof! {
            vstd::arithmetic::div_mod::lemma_mod_self_0(a as int);
        }
        return a;
    }
    let rest = a % b;
    let r = common(b, rest);
    proof! {
        lemma_step(a as int, b as int, r as int);
        assert forall|d: int| d > 0 && #[trigger] (a as int % d) == 0 && b as int % d == 0
            implies r as int % d == 0 by {
            lemma_rest(a as int, b as int, d);
        }
        lemma_divisor_is_smaller(a as int, r as int);
    }
    r
}

verus! {

/// Whether `width` divides `day` and every one of `edges`.
pub(super) open spec fn on_grid(day: u64, edges: Seq<u64>, width: int) -> bool {
    day as int % width == 0 && forall|i: int|
        0 <= i < edges.len() ==> #[trigger] edges[i] as int % width == 0
}

/// A common divisor of `b` and `a % b` divides `a`.
proof fn lemma_step(a: int, b: int, d: int)
    requires
        a >= 0,
        b > 0,
        d > 0,
        b % d == 0,
        (a % b) % d == 0,
    ensures
        a % d == 0,
{
    let k = b / d;
    let m = (a % b) / d;
    let q = a / b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a % b, d);
    assert(a == (k * q + m) * d) by (nonlinear_arith)
        requires
            a == b * q + a % b,
            b == d * k,
            a % b == d * m,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k * q + m, d);
}

/// A common divisor of `a` and `b` divides `a % b`.
proof fn lemma_rest(a: int, b: int, d: int)
    requires
        a >= 0,
        b > 0,
        d > 0,
        a % d == 0,
        b % d == 0,
    ensures
        (a % b) % d == 0,
{
    let k = b / d;
    let m = a / d;
    let q = a / b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, d);
    assert(a % b == (m - k * q) * d) by (nonlinear_arith)
        requires
            a == b * q + a % b,
            b == d * k,
            a == d * m,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(m - k * q, d);
}

/// A divisor of a positive number is at most that number.
proof fn lemma_divisor_is_smaller(a: int, d: int)
    requires
        a > 0,
        d > 0,
        a % d == 0,
    ensures
        d <= a,
{
    if d > a {
        vstd::arithmetic::div_mod::lemma_small_mod(a as nat, d as nat);
    }
}

/// What divides `width` divides what `width` divides.
proof fn lemma_divides_through(a: int, width: int, d: int)
    requires
        a >= 0,
        width > 0,
        d > 0,
        a % width == 0,
        width % d == 0,
    ensures
        a % d == 0,
{
    vstd::arithmetic::div_mod::lemma_small_mod(0, d as nat);
    lemma_step(a, width, d);
}

/// One edge more: the common divisor of the width so far and the next edge is
/// the widest of the edges up to it.
proof fn lemma_narrowed(day: u64, edges: Seq<u64>, next: int, width: u64, narrowed: u64)
    requires
        0 <= next < edges.len(),
        0 < width <= day,
        0 < narrowed <= width,
        on_grid(day, edges.take(next), width as int),
        forall|d: int|
            d > 0 && #[trigger] on_grid(day, edges.take(next), d) ==> width as int % d == 0,
        width as int % narrowed as int == 0,
        edges[next] as int % narrowed as int == 0,
        forall|d: int|
            d > 0 && #[trigger] (width as int % d) == 0 && edges[next] as int % d == 0
                ==> narrowed as int % d == 0,
    ensures
        on_grid(day, edges.take(next + 1), narrowed as int),
        forall|d: int|
            d > 0 && #[trigger] on_grid(day, edges.take(next + 1), d) ==> narrowed as int % d == 0,
{
    let before = edges.take(next);
    let after = edges.take(next + 1);
    lemma_divides_through(day as int, width as int, narrowed as int);
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] as int % narrowed as int
        == 0 by {
        if i < next {
            assert(after[i] == before[i]);
            lemma_divides_through(before[i] as int, width as int, narrowed as int);
        }
    }
    assert forall|d: int| d > 0 && #[trigger] on_grid(day, after, d) implies narrowed as int % d
        == 0 by {
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] as int % d
            == 0 by {
            assert(before[i] == after[i]);
        }
        assert(on_grid(day, before, d));
        assert(after[next] == edges[next]);
        assert(width as int % d == 0);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::widest;

    #[test]
    fn the_widest_grid_divides_the_day_and_every_edge() {
        let day = 86_400;
        assert_eq!(widest(day, &[]), day);
        assert_eq!(widest(day, &[0, 0]), day);
        assert_eq!(widest(day, &[0, 2_700]), 2_700);
        assert_eq!(widest(day, &[900, 2_700, 3_600]), 900);
        assert_eq!(widest(day, &[61]), 1);
        // Against the definition, on pairs of edges of an hour.
        let divides = |d: u64, n: u64| n.is_multiple_of(d);
        for a in (0..3_600).step_by(450) {
            for b in (0..3_600).step_by(225) {
                let plain = (1..=day)
                    .rev()
                    .find(|d| divides(*d, day) && divides(*d, a) && divides(*d, b));
                assert_eq!(Some(widest(day, &[a, b])), plain, "{a} {b}");
            }
        }
    }
}
