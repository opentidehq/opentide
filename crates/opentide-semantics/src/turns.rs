//! What powers of complex numbers near 1 have to do with each other, which the
//! theorems on angles rest on (`exact`, `one_double`): `(1 + ix/n)^n` settles
//! as `n` doubles, and the sine of a difference of angles is what it should be,
//! but for less and less.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::one_double::lemma_two_grows;
#[cfg(verus_keep_ghost)]
use crate::powers::*;
#[cfg(verus_keep_ghost)]
use crate::value::two_to;

verus! {

// --- Lengths -----------------------------------------------------------------
/// The square of a point's distance from the middle.
pub open spec fn square(p: Point) -> real {
    p.across * p.across + p.up * p.up
}

/// Whether a point is no further from the middle than this.
pub open spec fn within(p: Point, far: real) -> bool {
    far >= 0real && square(p) <= far * far
}

/// The one point less the other.
pub open spec fn less(p: Point, q: Point) -> Point {
    Point { across: p.across - q.across, up: p.up - q.up }
}

/// Two points added.
pub open spec fn plus(p: Point, q: Point) -> Point {
    Point { across: p.across + q.across, up: p.up + q.up }
}

/// The point on the other side of the axis.
pub open spec fn mirrored(p: Point) -> Point {
    Point { across: p.across, up: -p.up }
}

/// A square's root is no more than that of a greater square.
pub proof fn lemma_squares(a: real, b: real)
    requires
        b >= 0real,
        a * a <= b * b,
    ensures
        -b <= a <= b,
{
    assert(-b <= a <= b) by (nonlinear_arith)
        requires
            b >= 0real,
            a * a <= b * b,
    ;
}

/// The parts of a point are no greater than its distance.
pub proof fn lemma_parts(p: Point, far: real)
    requires
        within(p, far),
    ensures
        -far <= p.across <= far,
        -far <= p.up <= far,
{
    let (a, b) = (p.across, p.up);
    assert(a * a >= 0real && b * b >= 0real) by (nonlinear_arith);
    lemma_squares(a, far);
    lemma_squares(b, far);
}

/// A point is also within what is further.
pub proof fn lemma_further(p: Point, far: real, further: real)
    requires
        within(p, far),
        far <= further,
    ensures
        within(p, further),
{
    assert(far * far <= further * further) by (nonlinear_arith)
        requires
            0real <= far <= further,
    ;
}

/// Distances of a sum add up at most.
pub proof fn lemma_plus(p: Point, r: real, q: Point, t: real)
    requires
        within(p, r),
        within(q, t),
    ensures
        within(plus(p, q), r + t),
{
    let (a, b, c, d) = (p.across, p.up, q.across, q.up);
    let (s, u) = (square(p), square(q));
    let dot = a * c + b * d;
    assert(dot * dot <= s * u) by (nonlinear_arith)
        requires
            dot == a * c + b * d,
            s == a * a + b * b,
            u == c * c + d * d,
    ;
    assert(s >= 0real && u >= 0real) by (nonlinear_arith)
        requires
            s == a * a + b * b,
            u == c * c + d * d,
    ;
    let (rr, tt) = (r * r, t * t);
    assert(s * u <= rr * tt) by (nonlinear_arith)
        requires
            0real <= s <= rr,
            0real <= u <= tt,
    ;
    let far = r * t;
    assert(rr * tt == far * far) by (nonlinear_arith)
        requires
            rr == r * r,
            tt == t * t,
            far == r * t,
    ;
    assert(far >= 0real) by (nonlinear_arith)
        requires
            far == r * t,
            r >= 0real,
            t >= 0real,
    ;
    lemma_squares(dot, far);
    assert(square(plus(p, q)) == s + u + 2real * dot) by (nonlinear_arith)
        requires
            dot == a * c + b * d,
            s == a * a + b * b,
            u == c * c + d * d,
            square(plus(p, q)) == (a + c) * (a + c) + (b + d) * (b + d),
    ;
    assert((r + t) * (r + t) == rr + tt + 2real * far) by (nonlinear_arith)
        requires
            rr == r * r,
            tt == t * t,
            far == r * t,
    ;
}

/// Distances of a product multiply.
pub proof fn lemma_within_product(p: Point, r: real, q: Point, t: real)
    requires
        within(p, r),
        within(q, t),
    ensures
        within(product(p, q), r * t),
        square(product(p, q)) == square(p) * square(q),
{
    let (a, b, c, d) = (p.across, p.up, q.across, q.up);
    let (s, u) = (square(p), square(q));
    lemma_square_product(a, b, c, d);
    assert(square(product(p, q)) == s * u);
    assert(s >= 0real && u >= 0real) by (nonlinear_arith)
        requires
            s == a * a + b * b,
            u == c * c + d * d,
    ;
    let (rr, tt) = (r * r, t * t);
    assert(s * u <= rr * tt) by (nonlinear_arith)
        requires
            0real <= s <= rr,
            0real <= u <= tt,
    ;
    assert(rr * tt == (r * t) * (r * t)) by (nonlinear_arith)
        requires
            rr == r * r,
            tt == t * t,
    ;
    assert(r * t >= 0real) by (nonlinear_arith)
        requires
            r >= 0real,
            t >= 0real,
    ;
}

/// A product with a sum or a difference of products, term by term.
proof fn lemma_terms(a: real, p: real, e: real, q: real, f: real)
    ensures
        a * (p * e + q * f) == (a * p) * e + (a * q) * f,
        a * (p * e - q * f) == (a * p) * e - (a * q) * f,
        (p * e + q * f) * a == p * (e * a) + q * (f * a),
        (p * e - q * f) * a == p * (e * a) - q * (f * a),
{
    let (x, y) = (p * e, q * f);
    assert(a * (x + y) == a * x + a * y && a * (x - y) == a * x - a * y) by (nonlinear_arith);
    assert((x + y) * a == x * a + y * a && (x - y) * a == x * a - y * a) by (nonlinear_arith);
    assert(a * (p * e) == (a * p) * e) by (nonlinear_arith);
    assert(a * (q * f) == (a * q) * f) by (nonlinear_arith);
    assert((p * e) * a == p * (e * a)) by (nonlinear_arith);
    assert((q * f) * a == q * (f * a)) by (nonlinear_arith);
}

/// The square of a product's distance: `(ac - bd)^2 + (ad + bc)^2`.
proof fn lemma_square_product(a: real, b: real, c: real, d: real)
    ensures
        (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) == (a * a + b * b) * (
        c * c + d * d),
{
    let (x, y, z, w) = (a * c, b * d, a * d, b * c);
    assert((x - y) * (x - y) == x * x - 2real * (x * y) + y * y) by (nonlinear_arith);
    assert((z + w) * (z + w) == z * z + 2real * (z * w) + w * w) by (nonlinear_arith);
    assert(x * y == z * w) by (nonlinear_arith)
        requires
            x == a * c,
            y == b * d,
            z == a * d,
            w == b * c,
    ;
    let (aa, bb, cc, dd) = (a * a, b * b, c * c, d * d);
    assert(x * x == aa * cc) by (nonlinear_arith)
        requires
            x == a * c,
            aa == a * a,
            cc == c * c,
    ;
    assert(y * y == bb * dd) by (nonlinear_arith)
        requires
            y == b * d,
            bb == b * b,
            dd == d * d,
    ;
    assert(z * z == aa * dd) by (nonlinear_arith)
        requires
            z == a * d,
            aa == a * a,
            dd == d * d,
    ;
    assert(w * w == bb * cc) by (nonlinear_arith)
        requires
            w == b * c,
            bb == b * b,
            cc == c * c,
    ;
    assert((aa + bb) * (cc + dd) == aa * cc + aa * dd + bb * cc + bb * dd) by (nonlinear_arith);
}

// --- Powers of points --------------------------------------------------------
/// Products of points can be put together in any order.
pub proof fn lemma_together(p: Point, q: Point, r: Point)
    ensures
        product(p, product(q, r)) == product(product(p, q), r),
        product(p, q) == product(q, p),
{
    let (a, b, c, d, e, f) = (p.across, p.up, q.across, q.up, r.across, r.up);
    lemma_terms(a, c, e, d, f);
    lemma_terms(b, c, f, d, e);
    lemma_terms(a, c, f, d, e);
    lemma_terms(b, c, e, d, f);
    let (ac, bd, ad, bc) = (a * c, b * d, a * d, b * c);
    assert((ac - bd) * e == ac * e - bd * e && (ad + bc) * f == ad * f + bc * f)
        by (nonlinear_arith);
    assert((ac - bd) * f == ac * f - bd * f && (ad + bc) * e == ad * e + bc * e)
        by (nonlinear_arith);
    assert(a * c == c * a && b * d == d * b && a * d == d * a && b * c == c * b)
        by (nonlinear_arith);
}

/// A power of a sum of exponents.
pub proof fn lemma_repeated_sum(p: Point, m: nat, n: nat)
    ensures
        repeated(p, m + n) == product(repeated(p, m), repeated(p, n)),
    decreases m,
{
    let q = repeated(p, n);
    if m == 0 {
        assert(1real * q.across == q.across && 0real * q.up == 0real && 1real * q.up == q.up && 0real
            * q.across == 0real) by (nonlinear_arith);
    } else {
        lemma_repeated_sum(p, (m - 1) as nat, n);
        assert((m + n - 1) as nat == (m - 1) as nat + n);
        lemma_together(p, repeated(p, (m - 1) as nat), q);
    }
}

/// A power of a product.
pub proof fn lemma_repeated_product(p: Point, q: Point, n: nat)
    ensures
        repeated(product(p, q), n) == product(repeated(p, n), repeated(q, n)),
    decreases n,
{
    if n == 0 {
        assert(1real * 1real == 1real && 0real * 0real == 0real && 1real * 0real == 0real && 0real
            * 1real == 0real) by (nonlinear_arith);
    } else {
        let (r, s) = (repeated(p, (n - 1) as nat), repeated(q, (n - 1) as nat));
        lemma_repeated_product(p, q, (n - 1) as nat);
        // (p q) (r s) == (p r) (q s)
        lemma_together(p, q, product(r, s));
        lemma_together(q, r, s);
        lemma_together(r, q, s);
        lemma_together(p, r, product(q, s));
    }
}

/// Twice as many factors.
pub proof fn lemma_repeated_twice(p: Point, n: nat)
    ensures
        repeated(p, 2 * n) == product(repeated(p, n), repeated(p, n)),
        repeated(p, 2 * n) == repeated(product(p, p), n),
{
    lemma_repeated_sum(p, n, n);
    lemma_repeated_product(p, p, n);
}

/// The power of a mirrored point.
pub proof fn lemma_repeated_mirrored(p: Point, n: nat)
    ensures
        repeated(mirrored(p), n) == mirrored(repeated(p, n)),
    decreases n,
{
    if n > 0 {
        lemma_repeated_mirrored(p, (n - 1) as nat);
        let q = repeated(p, (n - 1) as nat);
        let (a, b, c, d) = (p.across, p.up, q.across, q.up);
        assert((-b) * (-d) == b * d && a * (-d) + (-b) * c == -(a * d + b * c)) by (nonlinear_arith);
    }
}

/// How a product changes with its factors.
proof fn lemma_changed(a: real, e: real, c: real, g: real)
    ensures
        a * e - c * g == a * (e - g) + (a - c) * g,
{
    assert(a * (e - g) == a * e - a * g) by (nonlinear_arith);
    assert((a - c) * g == a * g - c * g) by (nonlinear_arith);
}

/// Powers of two points that are near each other.
pub proof fn lemma_repeated_near(p: Point, q: Point, far: real, apart: real, n: nat)
    requires
        far >= 1real,
        within(p, far),
        within(q, far),
        within(less(p, q), apart),
    ensures
        within(repeated(p, n), raised(far, n)),
        within(repeated(q, n), raised(far, n)),
        within(less(repeated(p, n), repeated(q, n)), n as real * raised(far, n) * apart),
    decreases n,
{
    if n == 0 {
        assert(1real * 1real + 0real * 0real <= 1real * 1real) by (nonlinear_arith);
        assert(0real * 1real * apart == 0real) by (nonlinear_arith);
        assert(0real * 0real + 0real * 0real <= 0real * 0real) by (nonlinear_arith);
    } else {
        let one = (n - 1) as nat;
        let m = one as real;
        lemma_repeated_near(p, q, far, apart, one);
        let (r, s, w) = (repeated(p, one), repeated(q, one), raised(far, one));
        lemma_within_product(p, far, r, w);
        lemma_within_product(q, far, s, w);
        lemma_within_product(p, far, less(r, s), m * w * apart);
        lemma_within_product(less(p, q), apart, s, w);
        lemma_plus(
            product(p, less(r, s)),
            far * (m * w * apart),
            product(less(p, q), s),
            apart * w,
        );
        let (a, b, c, d) = (p.across, p.up, q.across, q.up);
        let (e, f, g, h) = (r.across, r.up, s.across, s.up);
        lemma_changed(a, e, c, g);
        lemma_changed(b, f, d, h);
        lemma_changed(a, f, c, h);
        lemma_changed(b, e, d, g);
        assert(less(product(p, r), product(q, s)) == plus(
            product(p, less(r, s)),
            product(less(p, q), s),
        ));
        let all = far * w;
        assert(far * (m * w * apart) == m * all * apart) by (nonlinear_arith)
            requires
                all == far * w,
        ;
        assert(apart * w <= all * apart) by (nonlinear_arith)
            requires
                all == far * w,
                far >= 1real,
                w >= 0real,
                apart >= 0real,
        ;
        assert(m * all * apart + all * apart == (m + 1real) * all * apart) by (nonlinear_arith);
        assert(n as real == m + 1real);
        lemma_further(
            less(repeated(p, n), repeated(q, n)),
            far * (m * w * apart) + apart * w,
            n as real * all * apart,
        );
    }
}

// --- Halving the steps -------------------------------------------------------
/// The first step towards an angle, and its share of it.
pub open spec fn step(x: real, k: nat) -> Point {
    Point { across: 1real, up: x / two_to(k) as real }
}

/// `x / 2^k`, and what it has to do with the next.
proof fn lemma_share(x: real, k: nat)
    ensures
        two_to(k) as real >= 1real,
        two_to(k + 1) as real == 2real * two_to(k) as real,
        (x / two_to(k) as real) * two_to(k) as real == x,
        x / two_to(k) as real == 2real * (x / two_to(k + 1) as real),
        x / two_to(k + 1) as real == (x / 2real) / two_to(k) as real,
        off(x, k) == 2real * off(x, k + 1),
        off(x, k) >= 0real,
        off(x, k) * two_to(k) as real == x * x,
{
    lemma_two_grows(0, k);
    let (n, d) = (two_to(k) as real, two_to(k + 1) as real);
    assert(two_to(k + 1) == 2 * two_to(k));
    assert(d == 2real * n);
    lemma_quotient(x, n);
    lemma_quotient(x, d);
    lemma_quotient(x / 2real, n);
    let xx = x * x;
    assert(xx >= 0real) by (nonlinear_arith)
        requires
            xx == x * x,
    ;
    lemma_quotient(xx, n);
    lemma_quotient(xx, d);
    let (y, z, w) = (x / d, (x / 2real) / n, xx / d);
    assert((2real * y) * n == y * d && z * d == 2real * (z * n) && (2real * w) * n == w * d)
        by (nonlinear_arith)
        requires
            d == 2real * n,
    ;
    lemma_equal(x / n, 2real * y, n);
    lemma_equal(y, z, d);
    lemma_equal(xx / n, 2real * w, n);
    assert(xx / n >= 0real) by (nonlinear_arith)
        requires
            (xx / n) * n == xx,
            xx >= 0real,
            n >= 1real,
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

/// A number that a first step stays within, whose power is at most 2.
proof fn lemma_no_further(x: real, k: nat) -> (far: real)
    requires
        x * x <= two_to(k) as real,
    ensures
        far == 1real + off(x, k) / 2real / two_to(k) as real,
        far >= 1real,
        raised(far, two_to(k)) <= 2real,
{
    lemma_share(x, k);
    let n = two_to(k) as real;
    let t = off(x, k) / 2real;
    assert(2real * t <= 1real) by (nonlinear_arith)
        requires
            (2real * t) * n == x * x,
            x * x <= n,
            n >= 1real,
    ;
    lemma_quotient(t, n);
    assert(t / n >= 0real) by (nonlinear_arith)
        requires
            (t / n) * n == t,
            t >= 0real,
            n >= 1real,
    ;
    lemma_apart(t, two_to(k), 1);
    let v = 1real - t / 1real;
    assert(v >= 0.5real);
    assert(raised(v, 1) == v) by {
        assert(raised(v, 0) == 1real);
        assert(v * 1real == v) by (nonlinear_arith);
    }
    let p = raised(1real + t / n, two_to(k));
    assert(p <= 2real) by (nonlinear_arith)
        requires
            p * v <= 1real,
            v >= 0.5real,
    ;
    1real + t / n
}

/// How far twice as many steps move the point.
#[verifier::spinoff_prover]
proof fn lemma_settles(x: real, k: nat)
    requires
        x * x <= two_to(k) as real,
    ensures
        within(less(turned(x, k + 1), turned(x, k)), off(x, k + 1)),
{
    lemma_share(x, k);
    let far = lemma_no_further(x, k);
    let (p, q) = (step(x, k + 1), step(x, k));
    let n = two_to(k) as real;
    let u = p.up;
    let twice = product(p, p);
    lemma_repeated_twice(p, two_to(k));
    let uu = u * u;
    assert(uu >= 0real) by (nonlinear_arith)
        requires
            uu == u * u,
    ;
    assert(twice == Point { across: 1real - uu, up: 2real * u }) by {
        assert(1real * 1real - u * u == 1real - uu);
        assert(1real * u + u * 1real == 2real * u) by (nonlinear_arith);
    }
    assert(q == Point { across: 1real, up: 2real * u });
    // The square of the share: `off / 2 / n == 2 uu`.
    let s = off(x, k) / 2real / n;
    lemma_quotient(off(x, k) / 2real, n);
    assert((2real * u) * n == x);
    assert(s == 2real * uu) by {
        assert((2real * uu) * n * n == s * n * n) by (nonlinear_arith)
            requires
                (2real * u) * n == x,
                uu == u * u,
                2real * (s * n) * n == x * x,
        ;
        assert(n * n > 0real) by (nonlinear_arith)
            requires
                n >= 1real,
        ;
        assert((2real * uu) * n * n == (2real * uu) * (n * n) && s * n * n == s * (n * n))
            by (nonlinear_arith);
        lemma_equal(2real * uu, s, n * n);
    }
    assert(within(twice, far)) by {
        assert((1real - uu) * (1real - uu) + (2real * u) * (2real * u) <= (1real + 2real * uu) * (
        1real + 2real * uu)) by (nonlinear_arith)
            requires
                uu == u * u,
                uu >= 0real,
        ;
    }
    assert(within(q, far)) by {
        assert(1real * 1real + (2real * u) * (2real * u) <= (1real + 2real * uu) * (1real + 2real
            * uu)) by (nonlinear_arith)
            requires
                uu == u * u,
        ;
    }
    assert(within(less(twice, q), uu)) by {
        assert((-uu) * (-uu) + 0real * 0real <= uu * uu) by (nonlinear_arith);
        assert(less(twice, q) == Point { across: -uu, up: 0real });
    }
    lemma_repeated_near(twice, q, far, uu, two_to(k));
    let w = raised(far, two_to(k));
    assert(n * w * uu <= off(x, k + 1)) by (nonlinear_arith)
        requires
            w <= 2real,
            uu >= 0real,
            n >= 1real,
            s == 2real * uu,
            s * n == off(x, k) / 2real,
            off(x, k) == 2real * off(x, k + 1),
    ;
    lemma_further(less(turned(x, k + 1), turned(x, k)), n * w * uu, off(x, k + 1));
}

/// What more steps leave, fewer leave too.
pub proof fn lemma_nested(x: real, k: nat, j: nat, p: Point)
    requires
        x * x <= two_to(k) as real,
        k <= j,
        may_be_at(x, j, p),
    ensures
        may_be_at(x, k, p),
    decreases j - k,
{
    if k < j {
        lemma_two_grows(k, k + 1);
        lemma_nested(x, k + 1, j, p);
        lemma_settles(x, k);
        lemma_share(x, k);
        lemma_parts(less(turned(x, k + 1), turned(x, k)), off(x, k + 1));
    }
}

/// What all points at an angle are, those of more steps are.
pub proof fn lemma_all_at(x: real, k: nat, j: nat, is: spec_fn(Point) -> bool)
    requires
        all_at(x, k, is),
        k <= j,
    ensures
        is(turned(x, j)),
{
    lemma_share(x, j);
    assert(may_be_at(x, j, turned(x, j)));
    lemma_nested(x, k, j, turned(x, j));
}

// --- Halves and differences of angles ----------------------------------------
/// Half an angle, twice.
pub proof fn lemma_halves(x: real, k: nat)
    ensures
        turned(x, k + 1) == product(turned(x / 2real, k), turned(x / 2real, k)),
{
    lemma_share(x, k);
    lemma_repeated_twice(step(x, k + 1), two_to(k));
}

/// The points on the way to an angle stay near.
pub proof fn lemma_near(x: real, k: nat)
    requires
        x * x <= two_to(k) as real,
    ensures
        within(turned(x, k), 2real),
{
    lemma_share(x, k);
    let far = lemma_no_further(x, k);
    let (q, n) = (step(x, k), two_to(k) as real);
    let u = q.up;
    let s = off(x, k) / 2real / n;
    lemma_quotient(off(x, k) / 2real, n);
    lemma_first(x, k);
    lemma_repeated_near(q, q, far, 0real, two_to(k));
    lemma_further(turned(x, k), raised(far, two_to(k)), 2real);
}

/// The first step is within the number that `lemma_no_further` gives.
proof fn lemma_first(x: real, k: nat)
    ensures
        within(step(x, k), 1real + off(x, k) / 2real / two_to(k) as real),
        2real * (off(x, k) / 2real / two_to(k) as real) == step(x, k).up * step(x, k).up,
        within(less(step(x, k), step(x, k)), 0real),
{
    lemma_share(x, k);
    let n = two_to(k) as real;
    let u = step(x, k).up;
    let s = off(x, k) / 2real / n;
    lemma_quotient(off(x, k) / 2real, n);
    assert(n * n > 0real) by (nonlinear_arith)
        requires
            n >= 1real,
    ;
    assert((2real * s) * (n * n) == (u * u) * (n * n)) by (nonlinear_arith)
        requires
            u * n == x,
            2real * (s * n) * n == x * x,
    ;
    lemma_equal(2real * s, u * u, n * n);
    assert(s >= 0real) by (nonlinear_arith)
        requires
            2real * s == u * u,
    ;
    assert(1real * 1real + u * u <= (1real + s) * (1real + s)) by (nonlinear_arith)
        requires
            2real * s == u * u,
    ;
    assert(0real * 0real + 0real * 0real <= 0real * 0real) by (nonlinear_arith);
}

/// The sine of a difference, but for `4ab / 2^k`.
#[verifier::spinoff_prover]
pub proof fn lemma_difference(a: real, b: real, k: nat)
    requires
        0real < b < a,
        a * a <= two_to(k) as real,
    ensures
        ({
            let (p, q) = (turned(a, k), turned(b, k));
            let far = 4real * (a * b / two_to(k) as real);
            &&& p.up * q.across - p.across * q.up >= turned(a - b, k).up - far
            &&& far * two_to(k) as real == 4real * (a * b)
        }),
{
    let n = two_to(k) as real;
    let c = a - b;
    lemma_share(a, k);
    lemma_share(b, k);
    lemma_share(c, k);
    assert(b * b <= a * a && c * c <= a * a) by (nonlinear_arith)
        requires
            0real < b < a,
            c == a - b,
    ;
    let f = lemma_no_further(a, k);
    let g = lemma_no_further(b, k);
    lemma_first(a, k);
    lemma_first(b, k);
    lemma_first(c, k);
    let (p, q, r) = (step(a, k), step(b, k), step(c, k));
    let (u, v) = (p.up, q.up);
    assert(r.up == u - v) by {
        assert((u - v) * n == c) by (nonlinear_arith)
            requires
                u * n == a,
                v * n == b,
                c == a - b,
        ;
        lemma_equal(r.up, u - v, n);
    }
    let both = product(p, mirrored(q));
    assert(v * v == (-v) * (-v)) by (nonlinear_arith);
    assert(within(mirrored(q), g));
    lemma_within_product(p, f, mirrored(q), g);
    let far = f * g;
    assert(far >= f) by (nonlinear_arith)
        requires
            far == f * g,
            f >= 1real,
            g >= 1real,
    ;
    assert(u >= 0real && v >= 0real && u - v >= 0real) by (nonlinear_arith)
        requires
            u * n == a,
            v * n == b,
            0real < b < a,
            n >= 1real,
    ;
    assert(r.up * r.up <= u * u) by (nonlinear_arith)
        requires
            r.up == u - v,
            0real <= v <= u,
    ;
    assert(square(r) <= square(p));
    lemma_further(p, f, far);
    let uv = u * v;
    assert(uv >= 0real) by (nonlinear_arith)
        requires
            uv == u * v,
            u >= 0real,
            v >= 0real,
    ;
    assert(both == Point { across: 1real + uv, up: u - v }) by {
        assert(1real * 1real - u * (-v) == 1real + uv && 1real * (-v) + u * 1real == u - v)
            by (nonlinear_arith)
            requires
                uv == u * v,
        ;
    }
    assert(within(less(both, r), uv)) by {
        assert(uv * uv + 0real * 0real <= uv * uv) by (nonlinear_arith);
        assert(less(both, r) == Point { across: uv, up: 0real });
    }
    lemma_repeated_near(both, r, far, uv, two_to(k));
    lemma_repeated_product(p, mirrored(q), two_to(k));
    lemma_repeated_mirrored(q, two_to(k));
    lemma_raised_product(f, g, two_to(k));
    let (y, z, w) = (raised(f, two_to(k)), raised(g, two_to(k)), raised(far, two_to(k)));
    lemma_raised_sign(f, two_to(k));
    lemma_raised_sign(g, two_to(k));
    assert(w <= 4real) by (nonlinear_arith)
        requires
            w == y * z,
            0real <= y <= 2real,
            0real <= z <= 2real,
    ;
    let ab = a * b;
    lemma_quotient(ab, n);
    let e = 4real * (ab / n);
    assert(n * uv == ab / n) by {
        assert((n * uv) * n == ab) by (nonlinear_arith)
            requires
                u * n == a,
                v * n == b,
                uv == u * v,
                ab == a * b,
        ;
        lemma_equal(n * uv, ab / n, n);
    }
    assert(n * w * uv <= e) by (nonlinear_arith)
        requires
            n * uv == ab / n,
            e == 4real * (ab / n),
            w <= 4real,
            uv >= 0real,
            n >= 1real,
    ;
    lemma_further(less(repeated(both, two_to(k)), turned(c, k)), n * w * uv, e);
    lemma_parts(less(repeated(both, two_to(k)), turned(c, k)), e);
    let (s, t) = (turned(a, k), turned(b, k));
    assert(s.across * (-t.up) + s.up * t.across == s.up * t.across - s.across * t.up)
        by (nonlinear_arith);
    assert(e * n == 4real * ab) by (nonlinear_arith)
        requires
            e == 4real * (ab / n),
            (ab / n) * n == ab,
    ;
}

// --- Where the sine is above 0 -----------------------------------------------
/// Some number of steps is more than any number.
pub proof fn lemma_enough_steps(x: real) -> (k: nat)
    ensures
        x <= two_to(k) as real,
{
    let f = x.floor();
    let k = if f < 0 {
        0
    } else {
        (f + 1) as nat
    };
    lemma_beyond(k);
    k
}

/// A power of 2 is above its exponent.
proof fn lemma_beyond(k: nat)
    ensures
        k < two_to(k),
    decreases k,
{
    if k > 0 {
        lemma_beyond((k - 1) as nat);
    }
}

/// What the sine of an angle between 0 and 2 is at least.
pub open spec fn at_least(x: real) -> real {
    let h = x / 2real;
    2real * ((h - h * h) * (1real - h * h))
}

/// It is above 0 there, by as much however many steps are taken.
pub proof fn lemma_above(x: real, k: nat)
    requires
        0real < x < 2real,
        k > 0,
    ensures
        turned(x, k).up >= at_least(x),
        at_least(x) > 0real,
{
    let h = x / 2real;
    let j = (k - 1) as nat;
    let hh = h * h;
    assert(0real < hh < h) by (nonlinear_arith)
        requires
            hh == h * h,
            0real < h < 1real,
    ;
    assert(two_to(0) == 1);
    lemma_share(h, j);
    lemma_share(h, 0);
    assert(may_be_at(h, j, turned(h, j)));
    lemma_nested(h, 0, j, turned(h, j));
    let first = step(h, 0);
    assert(turned(h, 0) == first) by {
        assert(repeated(first, 1) == product(first, repeated(first, 0)));
        let u = first.up;
        assert(1real * 1real - u * 0real == 1real && 1real * 0real + u * 1real == u)
            by (nonlinear_arith);
    }
    assert(first.up == h) by {
        assert((h / 1real) * 1real == h);
    }
    assert(off(h, 0) == hh) by {
        assert(off(h, 0) * 1real == hh);
    }
    lemma_halves(x, j);
    let p = turned(h, j);
    let (c, s) = (p.across, p.up);
    assert(s >= h - hh && c >= 1real - hh);
    assert(c * s + s * c >= 2real * ((h - hh) * (1real - hh))) by (nonlinear_arith)
        requires
            s >= h - hh,
            c >= 1real - hh,
            h - hh > 0real,
            1real - hh > 0real,
    ;
    assert((h - hh) * (1real - hh) > 0real) by (nonlinear_arith)
        requires
            h - hh > 0real,
            1real - hh > 0real,
    ;
}

/// Below an angle up to 7/2 whose sine is not below 0, sines are above 0: by
/// how much, and from how many steps on.
#[verifier::spinoff_prover]
pub proof fn lemma_above_before(a: real, c: real) -> (r: (real, nat))
    requires
        0real < c < a <= 3.5real,
    ensures
        r.0 > 0real,
        forall|k: nat| r.1 <= k && #[trigger] turned(a, k).up >= 0real ==> turned(c, k).up >= r.0,
{
    let (g, h) = (a / 2real, c / 2real);
    let (x, y, z) = (at_least(g), at_least(h), at_least(g - h));
    lemma_above(g, 1);
    lemma_above(h, 1);
    lemma_above(g - h, 1);
    let least = y * z / 2real;
    assert(least > 0real) by (nonlinear_arith)
        requires
            least == y * z / 2real,
            y > 0real,
            z > 0real,
    ;
    let i = lemma_enough_steps(8real * (g * h) / z + g * g);
    let from = i + 2;
    assert forall|k: nat| from <= k && #[trigger] turned(a, k).up >= 0real implies turned(c, k).up
        >= least by {
        let j = (k - 1) as nat;
        lemma_two_grows(i, j);
        let n = two_to(j) as real;
        lemma_halves(a, j);
        lemma_halves(c, j);
        lemma_above(g, j);
        lemma_above(h, j);
        lemma_above(g - h, j);
        let (gh, gg) = (g * h, g * g);
        assert(gh >= 0real && gg >= 0real) by (nonlinear_arith)
            requires
                gh == g * h,
                gg == g * g,
                g > 0real,
                h > 0real,
        ;
        let q = 8real * gh / z;
        lemma_quotient(8real * gh, z);
        assert(q >= 0real) by (nonlinear_arith)
            requires
                q * z == 8real * gh,
                gh >= 0real,
                z > 0real,
        ;
        lemma_difference(g, h, j);
        lemma_near(g, j);
        let (p, r) = (turned(g, j), turned(h, j));
        lemma_parts(p, 2real);
        let far = 4real * (gh / n);
        assert(far <= z / 2real) by (nonlinear_arith)
            requires
                far * n == 4real * gh,
                q * z == 8real * gh,
                q <= n,
                n >= 1real,
                z > 0real,
                gh >= 0real,
        ;
        let (s, t, u, v) = (p.up, p.across, r.up, r.across);
        assert(t >= 0real) by (nonlinear_arith)
            requires
                t * s + s * t >= 0real,
                s > 0real,
        ;
        assert(t * u >= 0real) by (nonlinear_arith)
            requires
                t >= 0real,
                u >= 0real,
        ;
        assert(v >= z / 4real) by (nonlinear_arith)
            requires
                s * v >= z / 2real,
                0real < s <= 2real,
                z > 0real,
        ;
        assert(v * u + u * v >= least) by (nonlinear_arith)
            requires
                v >= z / 4real,
                u >= y,
                y > 0real,
                z > 0real,
                least == y * z / 2real,
        ;
    }
    (least, from)
}

} // verus!
