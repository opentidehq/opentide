//! What whole powers of numbers have to do with each other, which the theorems
//! on roots, logarithms and angles rest on (`exact`, `one_double`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::exact::{over, raised, raised_to};

verus! {

/// A product is a product, whole numbers or not.
pub proof fn lemma_product(a: int, b: int)
    ensures
        (a * b) as real == a as real * b as real,
{
    assert((a * b) as real == a as real * b as real) by (nonlinear_arith);
}

/// How two fractions stand.
pub proof fn lemma_over(n: int, d: int, m: int, e: int)
    requires
        d > 0,
        e > 0,
    ensures
        (over(n, d) <= over(m, e)) == (n * e <= m * d),
        (over(n, d) == over(m, e)) == (n * e == m * d),
        over(n, d) * d as real == n as real,
{
    lemma_product(n, e);
    lemma_product(m, d);
    let (a, b, c, f) = (n as real, d as real, m as real, e as real);
    let (x, y) = (a / b, c / f);
    assert(x * b == a) by (nonlinear_arith)
        requires
            x == a / b,
            b > 0real,
    ;
    assert(y * f == c) by (nonlinear_arith)
        requires
            y == c / f,
            f > 0real,
    ;
    assert((x <= y) == (a * f <= c * b)) by (nonlinear_arith)
        requires
            x * b == a,
            y * f == c,
            b > 0real,
            f > 0real,
    ;
    assert((x == y) == (a * f == c * b)) by (nonlinear_arith)
        requires
            x * b == a,
            y * f == c,
            b > 0real,
            f > 0real,
    ;
}

/// A quotient times what it was divided by.
pub proof fn lemma_quotient(x: real, y: real)
    requires
        y != 0real,
    ensures
        (x / y) * y == x,
{
    assert((x / y) * y == x) by (nonlinear_arith)
        requires
            y != 0real,
    ;
}

/// Two numbers that give one product.
pub proof fn lemma_equal(a: real, b: real, by: real)
    requires
        by > 0real,
        a * by == b * by,
    ensures
        a == b,
{
    assert(a == b) by (nonlinear_arith)
        requires
            by > 0real,
            a * by == b * by,
    ;
}

/// A power of a number from 0 on, or above it.
pub proof fn lemma_raised_sign(x: real, n: nat)
    requires
        x >= 0real,
    ensures
        raised(x, n) >= 0real,
        x > 0real ==> raised(x, n) > 0real,
    decreases n,
{
    if n > 0 {
        lemma_raised_sign(x, (n - 1) as nat);
        let p = raised(x, (n - 1) as nat);
        assert(x * p >= 0real) by (nonlinear_arith)
            requires
                x >= 0real,
                p >= 0real,
        ;
        if x > 0real {
            assert(x * p > 0real) by (nonlinear_arith)
                requires
                    x > 0real,
                    p > 0real,
            ;
        }
    }
}

/// Powers of numbers from 0 on stand as the numbers do.
pub proof fn lemma_raised_grows(x: real, y: real, n: nat)
    requires
        0real <= x <= y,
    ensures
        raised(x, n) <= raised(y, n),
        x < y && n > 0 ==> raised(x, n) < raised(y, n),
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_raised_grows(x, y, less);
        lemma_raised_sign(x, less);
        lemma_raised_sign(y, less);
        let (p, q) = (raised(x, less), raised(y, less));
        assert(x * p <= y * q) by (nonlinear_arith)
            requires
                0real <= x <= y,
                0real <= p <= q,
        ;
        if x < y {
            assert(x * p < y * q) by (nonlinear_arith)
                requires
                    0real <= x < y,
                    0real <= p <= q,
                    q > 0real,
            ;
        }
    }
}

/// A power of a sum of exponents.
pub proof fn lemma_raised_sum(x: real, m: nat, n: nat)
    ensures
        raised(x, m + n) == raised(x, m) * raised(x, n),
    decreases m,
{
    if m > 0 {
        lemma_raised_sum(x, (m - 1) as nat, n);
        let (p, q) = (raised(x, (m - 1) as nat), raised(x, n));
        assert(x * (p * q) == (x * p) * q) by (nonlinear_arith);
        assert((m + n - 1) as nat == (m - 1) as nat + n);
    }
}

/// A power of a product.
pub proof fn lemma_raised_product(x: real, y: real, n: nat)
    ensures
        raised(x * y, n) == raised(x, n) * raised(y, n),
    decreases n,
{
    if n > 0 {
        lemma_raised_product(x, y, (n - 1) as nat);
        let (p, q) = (raised(x, (n - 1) as nat), raised(y, (n - 1) as nat));
        assert((x * y) * (p * q) == (x * p) * (y * q)) by (nonlinear_arith);
    }
}

/// A power of a power.
pub proof fn lemma_raised_twice(x: real, m: nat, n: nat)
    ensures
        raised(raised(x, m), n) == raised(x, m * n),
        raised(raised(x, n), m) == raised(x, m * n),
    decreases n,
{
    lemma_raised_one_way(x, m, n);
    lemma_raised_one_way(x, n, m);
    assert(m * n == n * m) by (nonlinear_arith);
}

/// The first half of it.
proof fn lemma_raised_one_way(x: real, m: nat, n: nat)
    ensures
        raised(raised(x, m), n) == raised(x, m * n),
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_raised_one_way(x, m, less);
        lemma_raised_sum(x, m, m * less);
        assert(m * n == m + m * less) by (nonlinear_arith)
            requires
                less == n - 1,
        ;
    } else {
        assert(m * 0 == 0);
    }
}

/// Powers of 1.
pub proof fn lemma_raised_one(n: nat)
    ensures
        raised(1real, n) == 1real,
    decreases n,
{
    if n > 0 {
        lemma_raised_one((n - 1) as nat);
    }
}

/// Bernoulli's inequality.
proof fn lemma_bernoulli(h: real, n: nat)
    requires
        h >= -1real,
    ensures
        raised(1real + h, n) >= 1real + n as real * h,
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_bernoulli(h, less);
        let (p, m) = (raised(1real + h, less), less as real);
        assert((1real + h) * p >= 1real + (m + 1real) * h) by (nonlinear_arith)
            requires
                h >= -1real,
                p >= 1real + m * h,
                m >= 0real,
        ;
        assert(n as real == m + 1real);
    } else {
        assert(0real * h == 0real) by (nonlinear_arith);
    }
}

/// The theorem that all here goes back to: what is below `e^x` for one number
/// of steps is not above what is above it for another.
pub proof fn lemma_apart(x: real, n: nat, m: nat)
    requires
        n > 0,
        m > 0,
        n as real + x > 0real,
        m as real - x > 0real,
    ensures
        raised(1real + x / n as real, n) * raised(1real - x / m as real, m) <= 1real,
{
    let (a, b) = (n as real, m as real);
    let h = x / (a * b);
    assert(a * b > 0real) by (nonlinear_arith)
        requires
            a > 0real,
            b > 0real,
    ;
    lemma_quotient(x, a * b);
    lemma_quotient(x, a);
    lemma_quotient(x, b);
    let (u, v) = (x / a, x / b);
    assert(u == b * h) by (nonlinear_arith)
        requires
            u * a == x,
            h * (a * b) == x,
            a > 0real,
    ;
    assert(v == a * h) by (nonlinear_arith)
        requires
            v * b == x,
            h * (a * b) == x,
            b > 0real,
    ;
    assert(1real + u > 0real) by (nonlinear_arith)
        requires
            u * a == x,
            a + x > 0real,
            a > 0real,
    ;
    assert(1real - v > 0real) by (nonlinear_arith)
        requires
            v * b == x,
            b - x > 0real,
            b > 0real,
    ;
    assert(h > -1real) by (nonlinear_arith)
        requires
            1real + b * h > 0real,
            b >= 1real,
    ;
    assert(h < 1real) by (nonlinear_arith)
        requires
            1real - a * h > 0real,
            a >= 1real,
    ;
    lemma_bernoulli(h, m);
    lemma_bernoulli(-h, n);
    assert(a * (-h) == -(a * h)) by (nonlinear_arith);
    let (p, q) = (raised(1real + h, m), raised(1real - h, n));
    assert(1real + -h == 1real - h);
    lemma_raised_grows(1real + u, p, n);
    lemma_raised_grows(1real - v, q, m);
    lemma_raised_twice(1real + h, m, n);
    lemma_raised_twice(1real - h, m, n);
    let all = m * n;
    let (s, t) = (raised(1real + h, all), raised(1real - h, all));
    lemma_raised_product(1real + h, 1real - h, all);
    assert((1real + h) * (1real - h) <= 1real) by (nonlinear_arith);
    assert((1real + h) * (1real - h) >= 0real) by (nonlinear_arith)
        requires
            -1real < h < 1real,
    ;
    lemma_raised_grows((1real + h) * (1real - h), 1real, all);
    lemma_raised_one(all);
    let (y, z) = (raised(1real + u, n), raised(1real - v, m));
    lemma_raised_sign(1real + u, n);
    lemma_raised_sign(1real - v, m);
    assert(y * z <= s * t) by (nonlinear_arith)
        requires
            0real <= y <= s,
            0real <= z <= t,
    ;
}

/// A whole power as a quotient of powers.
pub proof fn lemma_raised_to(x: real, n: int)
    requires
        x > 0real,
    ensures
        raised_to(x, n) > 0real,
        n < 0 ==> raised_to(x, n) * raised(x, (-n) as nat) == 1real,
{
    if n >= 0 {
        lemma_raised_sign(x, n as nat);
    } else {
        let p = raised(x, (-n) as nat);
        lemma_raised_sign(x, (-n) as nat);
        lemma_quotient(1real, p);
        let r = 1real / p;
        assert(r > 0real) by (nonlinear_arith)
            requires
                r * p == 1real,
                p > 0real,
        ;
    }
}

/// A power of a whole power.
pub proof fn lemma_raised_to_twice(x: real, n: int, m: nat)
    requires
        x > 0real,
    ensures
        raised(raised_to(x, n), m) == raised_to(x, n * m),
{
    if n >= 0 {
        lemma_raised_twice(x, n as nat, m);
        assert(n * m >= 0) by (nonlinear_arith)
            requires
                n >= 0,
                m >= 0,
        ;
    } else {
        let k = (-n) as nat;
        lemma_raised_to(x, n);
        lemma_raised_twice(x, k, m);
        lemma_raised_product(raised_to(x, n), raised(x, k), m);
        lemma_raised_one(m);
        assert(n * m == -(k * m)) by (nonlinear_arith)
            requires
                k == -n,
        ;
        let (a, b) = (raised(raised_to(x, n), m), raised(x, k * m));
        lemma_raised_sign(x, k * m);
        if m == 0 {
            assert(k * m == 0);
        } else {
            assert(k * m > 0) by (nonlinear_arith)
                requires
                    k > 0,
                    m > 0,
            ;
        }
        lemma_quotient(1real, b);
        let c = 1real / b;
        assert(a == c) by (nonlinear_arith)
            requires
                a * b == 1real,
                c * b == 1real,
                b > 0real,
        ;
    }
}

} // verus!
