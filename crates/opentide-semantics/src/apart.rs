//! That the fractions on the two sides of each root, logarithm and angle
//! (`exact`) are apart: none that is at most the value is greater than one that
//! is at least it. So each rounds to one double (`one_double`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::one_double::*;
#[cfg(verus_keep_ghost)]
use crate::powers::*;
#[cfg(verus_keep_ghost)]
use crate::turns::*;
#[cfg(verus_keep_ghost)]
use crate::value::two_to;

verus! {

// --- Powers ------------------------------------------------------------------
/// The sides of a root.
pub proof fn lemma_root_apart(x: real)
    ensures
        is_apart(root(x)),
{
    let of = root(x);
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        if a > 0real {
            lemma_squares(a, b);
        }
    }
}

/// The sides of a power of e.
pub proof fn lemma_exp_apart(x: real)
    ensures
        is_apart(exponential(x)),
{
    let of = exponential(x);
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        let n = choose|n: nat|
            n > 0 && n as real + x > 0real && a <= #[trigger] raised(1real + x / n as real, n);
        let m = choose|m: nat|
            m > 0 && m as real - x > 0real && b * #[trigger] raised(1real - x / m as real, m)
                >= 1real;
        lemma_apart(x, n, m);
        lemma_share_below(x, m);
        let (u, v) = (raised(1real + x / n as real, n), raised(1real - x / m as real, m));
        lemma_raised_sign(1real - x / m as real, m);
        assert(a <= b) by (nonlinear_arith)
            requires
                a <= u,
                u * v <= 1real,
                b * v >= 1real,
                v > 0real,
        ;
    }
}

/// `1 - x/n` is above 0 where `x` is below `n`.
pub proof fn lemma_share_below(x: real, n: nat)
    requires
        n > 0,
        n as real - x > 0real,
    ensures
        1real - x / n as real > 0real,
{
    let m = n as real;
    lemma_quotient(x, m);
    let q = x / m;
    assert(1real - q > 0real) by (nonlinear_arith)
        requires
            q * m == x,
            m - x > 0real,
            m > 0real,
    ;
}

/// The sides of a logarithm to the base e.
pub proof fn lemma_natural_apart(x: real)
    ensures
        is_apart(natural(x)),
{
    let of = natural(x);
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        let n = choose|n: nat|
            n > 0 && n as real - a > 0real && x * #[trigger] raised(1real - a / n as real, n)
                >= 1real;
        let m = choose|m: nat|
            m > 0 && m as real + b > 0real && x <= #[trigger] raised(1real + b / m as real, m);
        if b < a {
            let (u, v) = (1real - a / n as real, 1real - b / n as real);
            let k = n as real;
            lemma_share_below(a, n);
            lemma_quotient(a, k);
            lemma_quotient(b, k);
            assert(u < v) by (nonlinear_arith)
                requires
                    (a / k) * k == a,
                    (b / k) * k == b,
                    b < a,
                    k > 0real,
                    u == 1real - a / k,
                    v == 1real - b / k,
            ;
            lemma_raised_grows(u, v, n);
            lemma_raised_sign(u, n);
            lemma_apart(b, m, n);
            let (p, q, r) = (raised(u, n), raised(v, n), raised(1real + b / m as real, m));
            assert(false) by (nonlinear_arith)
                requires
                    x * p >= 1real,
                    0real < p < q,
                    x <= r,
                    r * q <= 1real,
            ;
        }
    }
}

/// Whole powers of a number above 0 with more or fewer factors.
pub proof fn lemma_raised_to_sum(x: real, n: int, k: nat)
    requires
        x > 0real,
    ensures
        raised_to(x, n + k) == raised_to(x, n) * raised(x, k),
{
    lemma_raised_to(x, n);
    lemma_raised_to(x, n + k);
    let (a, b, c) = (raised_to(x, n), raised_to(x, n + k), raised(x, k));
    if n >= 0 {
        lemma_raised_sum(x, n as nat, k);
    } else if n + k >= 0 {
        // x^k = x^-n x^(n+k)
        lemma_raised_sum(x, (-n) as nat, (n + k) as nat);
        let d = raised(x, (-n) as nat);
        assert(a * c == b) by (nonlinear_arith)
            requires
                a * d == 1real,
                c == d * b,
        ;
    } else {
        lemma_raised_sum(x, (-n - k) as nat, k);
        lemma_raised_sign(x, (-n - k) as nat);
        let (d, e) = (raised(x, (-n) as nat), raised(x, (-n - k) as nat));
        assert((a * c) * e == b * e) by (nonlinear_arith)
            requires
                a * d == 1real,
                b * e == 1real,
                d == e * c,
        ;
        lemma_equal(a * c, b, e);
    }
}

/// Which of two exponents is the greater, from the powers.
pub proof fn lemma_exponents(x: real, n: int, m: int)
    requires
        x > 0real,
        x > 1real ==> raised_to(x, n) <= raised_to(x, m),
        x < 1real ==> raised_to(x, n) >= raised_to(x, m),
        x != 1real,
    ensures
        n <= m,
{
    if n > m {
        let k = (n - m) as nat;
        lemma_raised_to_sum(x, m, k);
        lemma_raised_to(x, m);
        lemma_raised_one(k);
        let (a, b) = (raised_to(x, m), raised(x, k));
        if x > 1real {
            lemma_raised_grows(1real, x, k);
            assert(a * b > a) by (nonlinear_arith)
                requires
                    a > 0real,
                    b > 1real,
            ;
        } else {
            lemma_raised_grows(x, 1real, k);
            assert(a * b < a) by (nonlinear_arith)
                requires
                    a > 0real,
                    b < 1real,
            ;
        }
    }
}

/// The sides of a logarithm to a base.
pub proof fn lemma_logarithm_apart(x: real, base: real)
    requires
        x > 0real,
        base > 0real,
        base != 1real,
    ensures
        is_apart(logarithm(x, base)),
{
    let of = logarithm(x, base);
    let falls = base < 1real;
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        let (p, q) = choose|p: int, q: nat| #[trigger]
            writes(p, q, a) && if falls {
                raised_to(base, p) >= raised(x, q)
            } else {
                raised_to(base, p) <= raised(x, q)
            };
        let (r, s) = choose|p: int, q: nat| #[trigger]
            writes(p, q, b) && if falls {
                raised_to(base, p) <= raised(x, q)
            } else {
                raised_to(base, p) >= raised(x, q)
            };
        let (c, d) = (raised_to(base, p), raised_to(base, r));
        lemma_raised_to(base, p);
        lemma_raised_to(base, r);
        lemma_raised_sign(x, q);
        lemma_raised_sign(x, s);
        lemma_raised_to_twice(base, p, s);
        lemma_raised_to_twice(base, r, q);
        lemma_raised_twice(x, q, s);
        if falls {
            lemma_raised_grows(raised(x, q), c, s);
            lemma_raised_grows(d, raised(x, s), q);
        } else {
            lemma_raised_grows(c, raised(x, q), s);
            lemma_raised_grows(raised(x, s), d, q);
        }
        lemma_exponents(base, p * s, r * q);
        lemma_over(p, q as int, r, s as int);
    }
}

/// The sides of a power.
pub proof fn lemma_power_apart(x: real, p: int, q: nat)
    requires
        q > 0,
    ensures
        is_apart(power_of(x, p, q)),
{
    let of = power_of(x, p, q);
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        if b < a {
            lemma_raised_grows(b, a, q);
        }
    }
}

// --- Angles ------------------------------------------------------------------
/// What is known in two ways of the point at an angle holds of one point.
proof fn lemma_both(x: real, is: spec_fn(Point) -> bool, also: spec_fn(Point) -> bool) -> (p: Point)
    requires
        at_angle(x, is),
        at_angle(x, also),
    ensures
        is(p),
        also(p),
{
    let k = choose|k: nat| #[trigger] all_at(x, k, is);
    let j = choose|j: nat| #[trigger] all_at(x, j, also);
    let i = if k < j {
        j
    } else {
        k
    };
    lemma_all_at(x, k, i, is);
    lemma_all_at(x, j, i, also);
    turned(x, i)
}

/// The sides of a sine, a cosine and a tangent.
pub proof fn lemma_circle_apart(x: real)
    ensures
        is_apart(sine(x)),
        is_apart(cosine(x)),
        is_apart(tangent(x)),
{
    let (of, or, on) = (sine(x), cosine(x), tangent(x));
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        let p = lemma_both(x, |p: Point| a <= p.up, |p: Point| p.up <= b);
    }
    assert forall|a: real, b: real| #[trigger] (or.below)(a) && #[trigger] (or.above)(b) implies a
        <= b by {
        let p = lemma_both(x, |p: Point| a <= p.across, |p: Point| p.across <= b);
    }
    assert forall|a: real, b: real| #[trigger] (on.below)(a) && #[trigger] (on.above)(b) implies a
        <= b by {
        let p = lemma_both(
            x,
            |p: Point| p.across != 0real && a <= p.up / p.across,
            |p: Point| p.across != 0real && p.up / p.across <= b,
        );
    }
}

/// The points at two angles, the greater up to 7/2, after so many steps that
/// the sine of the difference shows: both are where `is` and `also` say.
proof fn lemma_two_points(
    a: real,
    b: real,
    is: spec_fn(Point) -> bool,
    also: spec_fn(Point) -> bool,
) -> (r: (Point, Point))
    requires
        0real < b < a <= 3.5real,
        at_angle(a, is),
        at_angle(b, also),
    ensures
        is(r.0),
        also(r.1),
        r.0.up >= 0real ==> r.1.up > 0real && r.0.up * r.1.across - r.0.across * r.1.up > 0real,
        a < 2real ==> r.0.up > 0real,
{
    let k = choose|k: nat| #[trigger] all_at(a, k, is);
    let j = choose|j: nat| #[trigger] all_at(b, j, also);
    let c = a - b;
    let (y, from) = lemma_above_before(a, b);
    let (z, since) = lemma_above_before(a, c);
    let ab = a * b;
    let q = 4real * ab / z;
    let i = lemma_enough_steps(q + 1real);
    let l = lemma_enough_steps(a * a);
    let all = k + j + from + since + i + l + 1;
    lemma_two_grows(i, all);
    lemma_two_grows(l, all);
    lemma_all_at(a, k, all, is);
    lemma_all_at(b, j, all, also);
    lemma_difference(a, b, all);
    lemma_quotient(4real * ab, z);
    let n = two_to(all) as real;
    let far = 4real * (ab / n);
    assert(far < z) by (nonlinear_arith)
        requires
            far * n == 4real * ab,
            q * z == 4real * ab,
            q < n,
            z > 0real,
            n >= 1real,
    ;
    if a < 2real {
        lemma_above(a, all);
    }
    (turned(a, all), turned(b, all))
}

/// The sides of the angle of a point.
#[verifier::spinoff_prover]
pub proof fn lemma_angle_apart(x: real, y: real)
    requires
        y > 0real || (y == 0real && x < 0real),
    ensures
        is_apart(angle_of(x, y)),
{
    let of = angle_of(x, y);
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        if b < a {
            let is = |p: Point| p.up >= 0real && y * p.across >= x * p.up;
            let also = |p: Point| p.up <= 0real || y * p.across <= x * p.up;
            let (p, q) = lemma_two_points(a, b, is, also);
            let (s, t, u, v) = (p.up, p.across, q.up, q.across);
            let (sv, tu, su) = (s * v, t * u, s * u);
            assert(y * sv <= x * su) by (nonlinear_arith)
                requires
                    y * v <= x * u,
                    s >= 0real,
                    sv == s * v,
                    su == s * u,
            ;
            assert(y * tu >= x * su) by (nonlinear_arith)
                requires
                    y * t >= x * s,
                    u > 0real,
                    tu == t * u,
                    su == s * u,
            ;
            let more = sv - tu;
            assert(y * more <= 0real) by (nonlinear_arith)
                requires
                    y * sv <= x * su,
                    y * tu >= x * su,
                    more == sv - tu,
            ;
            if y > 0real {
                assert(y * more > 0real) by (nonlinear_arith)
                    requires
                        y > 0real,
                        more > 0real,
                ;
            } else {
                assert(0real * v == 0real && x * u < 0real) by (nonlinear_arith)
                    requires
                        x < 0real,
                        u > 0real,
                ;
            }
        }
    }
}

/// Two products, the one square of a tangent less than the other.
proof fn lemma_steeper(s: real, t: real, w: real, z: real, u: real, v: real)
    requires
        s > 0real,
        w > 0real,
        t >= 0real,
        u >= 0real,
        v >= 0real,
        u > 0real || v > 0real,
        s * s * v <= t * t * u,
        z <= 0real || w * w * v >= z * z * u,
    ensures
        s * z - t * w <= 0real,
{
    let (a, b) = (s * z, t * w);
    assert(b >= 0real) by (nonlinear_arith)
        requires
            b == t * w,
            t >= 0real,
            w > 0real,
    ;
    if z <= 0real {
        assert(a <= 0real) by (nonlinear_arith)
            requires
                a == s * z,
                s > 0real,
                z <= 0real,
        ;
    } else if a > b {
        let (ss, tt, ww, zz) = (s * s, t * t, w * w, z * z);
        assert(ss > 0real && ww > 0real && zz > 0real && tt >= 0real) by (nonlinear_arith)
            requires
                ss == s * s,
                tt == t * t,
                ww == w * w,
                zz == z * z,
                s > 0real,
                w > 0real,
                z > 0real,
        ;
        let (aa, bb) = (ss * zz, tt * ww);
        assert(aa > bb) by (nonlinear_arith)
            requires
                aa == ss * zz,
                bb == tt * ww,
                ss == s * s,
                tt == t * t,
                ww == w * w,
                zz == z * z,
                a == s * z,
                b == t * w,
                a > b,
                b >= 0real,
        ;
        assert(v * aa <= (tt * u) * zz) by (nonlinear_arith)
            requires
                aa == ss * zz,
                ss * v <= tt * u,
                zz > 0real,
        ;
        assert((zz * u) * tt <= v * bb) by (nonlinear_arith)
            requires
                bb == tt * ww,
                zz * u <= ww * v,
                tt >= 0real,
        ;
        assert((tt * u) * zz == (zz * u) * tt) by (nonlinear_arith);
        if v > 0real {
            assert(v * aa > v * bb) by (nonlinear_arith)
                requires
                    v > 0real,
                    aa > bb,
            ;
        } else {
            assert(ww * 0real == 0real);
            assert(zz * u > 0real) by (nonlinear_arith)
                requires
                    zz > 0real,
                    u > 0real,
            ;
        }
    }
}

/// The sides of the angles whose tangent has a known square.
#[verifier::spinoff_prover]
pub proof fn lemma_steep_apart(by: real, u: real, v: real)
    requires
        by > 0real,
        u >= 0real,
        v >= 0real,
        u > 0real || v > 0real,
    ensures
        is_apart(steep(by, u, v)),
{
    let of = steep(by, u, v);
    assert forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) implies a
        <= b by {
        if b < a {
            let (c, d) = (a / by, b / by);
            lemma_quotient(a, by);
            lemma_quotient(b, by);
            assert(0real < d < c <= 1.75real) by (nonlinear_arith)
                requires
                    c * by == a,
                    d * by == b,
                    0real < b < a,
                    a <= 1.75real * by,
                    by > 0real,
            ;
            let is = |p: Point|
                p.across >= 0real && p.up * p.up * v <= p.across * p.across * u;
            let also = |p: Point|
                p.across <= 0real || p.up * p.up * v >= p.across * p.across * u;
            let (p, q) = lemma_two_points(c, d, is, also);
            lemma_steeper(p.up, p.across, q.up, q.across, u, v);
        }
    }
}

} // verus!
