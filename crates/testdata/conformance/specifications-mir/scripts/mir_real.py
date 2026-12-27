"""Roots, logarithms and angles of the detection MIR, to the nearest ``real`` (specs/mir.md#roots-logarithms-and-angles).

Only ``int`` and ``Fraction``. Arguments are exact values of an ``int`` or a ``real``, so their denominators are powers of 2,
except the variance given to ``sqrt``, which is any fraction that is at least 0.
Each function takes ``nearest``, the reference's rounding of an exact number to a double, half to even, and gives what that
gives (a ``float``, or ``MISSING`` past the greatest double), or ``None`` where the function is undefined.

``sqrt`` rounds an exact root itself and an irrational one from the middle of its bounds, and ``pow`` rounds a rational power
from its exact value unless that is past 2300 bits. For every other value ``enclose(n)`` gives two fractions that it lies
between, closer as ``n`` grows: a partial sum of a series and a bound on the rest, rounded outwards at every step. When both
round to one double, that is the result; else ``n`` doubles. The loop ends since no such value is half way between two doubles:
``exp``, ``log``, ``sin``, ``cos``, ``tan``, ``asin``, ``acos`` and ``atan`` of a fraction are transcendental but for the zeros,
``exp(0) = 1`` and ``cos(0) = 1``, which are doubles. Every angle of ``atan2`` but 0 is transcendental too: ``pi`` is, and any
other angle has the rational tangent ``y/x``, while a nonzero algebraic angle has a transcendental tangent. That holds also
where ``y/x`` is itself half way between two doubles. ``log`` and ``pow`` say why in their own words.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from functools import lru_cache
from typing import Any

Nearest = Callable[[Fraction], Any]
Bounds = tuple[Fraction, Fraction]  # the value is at least the first and at most the second

OVER = Fraction(2**1024)  # rounds past the greatest double; e^710 is greater
UNDER = Fraction(1, 2**1076)  # rounds to 0; e^-746 is smaller

# The divisor of the k-th term of a series, from that of the term before. None is smaller than the one before, and they grow without end.
EXP = lambda k, d: d * k  # noqa: E731 -- k!
SIN = lambda k, d: d * 2 * k * (2 * k + 1)  # noqa: E731 -- (2k + 1)!
COS = lambda k, d: d * (2 * k - 1) * 2 * k  # noqa: E731 -- (2k)!
ODD = lambda k, d: 2 * k + 1  # noqa: E731 -- atan and atanh


# --- Rounding and bounds ------------------------------------------------------------------------


def unsigned(value: Any) -> Any:
    """A zero has no sign."""
    return 0.0 if value == 0 else value


def rounded(enclose: Callable[[int], Bounds | None], nearest: Nearest) -> Any:
    """The double that the value of ``enclose`` rounds to: rounding keeps the order, so bounds that round alike settle it.

    Bounds that are both past the greatest double must have one sign, since ``nearest`` gives ``MISSING`` on either side. Only
    ``power`` and ``exp`` give bounds that far out, and theirs have one sign. A -0.0 and a 0.0 are alike.
    """
    n = 80
    while True:
        if (bounds := enclose(n)) is not None and (low := nearest(bounds[0])) == nearest(bounds[1]):
            return unsigned(low)
        n *= 2


def times(q: Fraction | int, bounds: Bounds) -> Bounds:
    """``q`` times a value."""
    low, high = q * bounds[0], q * bounds[1]
    return (low, high) if q >= 0 else (high, low)


def plus(a: Bounds, b: Bounds) -> Bounds:
    return a[0] + b[0], a[1] + b[1]


def quotient(a: Bounds, b: Bounds) -> Bounds | None:
    """``a / b``, or ``None`` while ``b`` may be 0."""
    if b[0] <= 0 <= b[1]:
        return None
    ends = [x / y for x in a for y in b]
    return min(ends), max(ends)


def increasing(f: Callable[[Fraction, int], Bounds], x: Bounds, n: int) -> Bounds:
    """An increasing function of a value."""
    return f(x[0], n)[0], f(x[1], n)[1]


def isqrt(a: int) -> int:
    """The greatest ``s`` with ``s * s <= a``: Newton's steps from above."""
    if a < 2:
        return a
    s = 1 << (a.bit_length() + 1) // 2
    while (t := (s + a // s) >> 1) < s:
        s = t
    return s


def root(x: Fraction, n: int) -> Bounds:
    """Bounds of the root of ``x >= 0``: the root twice where it is a multiple of 2^-m, else ``s`` and ``s + 1`` times 2^-m.

    Where ``x > 0``, ``x * 4^m >= 4^n``, so ``s >= 2^n``. Of 0 both are 0.
    """
    m = n + 1 + (x.denominator.bit_length() - x.numerator.bit_length()) // 2
    scaled = x * Fraction(4) ** m
    s = isqrt(scaled.numerator // scaled.denominator)
    return s / Fraction(2) ** m, (s + (s * s != scaled)) / Fraction(2) ** m


# --- Series -------------------------------------------------------------------------------------


def series(y: Fraction, n: int, divisor: Callable[[int, int], int], alternating: bool) -> tuple[int, int]:
    """The sum of ``(±y)^k / d(k)`` over ``k >= 0``, in units of 2^-n, for ``0 <= y <= 3/4`` and ``d(0) = 1``.

    The power ``y^k`` is rounded down in ``under`` and up in ``over`` after each product, and so is each term. A term is at
    most 3/4 of the one before, so all from the first left out sum to at most 4 times it, in size; it is at most 1 unit.

    It ends for ``n >= 2``: ``over`` may stay at 1 to 3 units for good, but ``d`` grows, so the term gets to 1 unit.
    """
    below, above = (y.numerator << n) // y.denominator, -((-y.numerator << n) // y.denominator)
    low = high = under = over = 1 << n
    k, d = 0, 1
    while True:
        k, d = k + 1, divisor(k + 1, d)
        under, over = under * below >> n, -(-over * above >> n)
        least, most = under // d, -(-over // d)
        if most <= 1:
            return low - 4, high + 4
        if alternating and k % 2:
            least, most = -most, -least
        low, high = low + least, high + most


def between(y: Fraction, n: int, divisor: Callable[[int, int], int], alternating: bool) -> Bounds:
    low, high = series(y, n, divisor, alternating)
    return Fraction(low, 1 << n), Fraction(high, 1 << n)


def odd(z: Fraction, n: int, divisor: Callable[[int, int], int], alternating: bool) -> Bounds:
    """``z`` times a series in ``z * z``, so that a small ``z`` keeps all its digits: ``sin``, ``atan`` and ``atanh``."""
    return times(z, between(z * z, n, divisor, alternating))


def near_one(m: Fraction, n: int) -> Bounds:
    """``ln m = 2 atanh((m - 1) / (m + 1))``, for ``3/4 <= m <= 2``."""
    return times(2, odd((m - 1) / (m + 1), n, ODD, False))


def ln(x: Fraction, n: int) -> Bounds:
    """``ln x = e ln 2 + ln m``, with ``x = m 2^e`` and ``3/4 <= m <= 3/2``: the two terms never cancel."""
    e = x.numerator.bit_length() - x.denominator.bit_length()  # x / 2^e is between 1/2 and 2
    m = x / Fraction(2) ** e
    if not Fraction(3, 4) <= m <= Fraction(3, 2):
        e, m = (e + 1, m / 2) if m > 1 else (e - 1, m * 2)
    return plus(times(e, near_one(Fraction(2), n)), near_one(m, n))


def e_to(x: Fraction, n: int) -> Bounds:
    """Bounds of ``min(e^x, 2^1024)``, which rounds as ``e^x`` does.

    ``increasing`` keeps it so, for this minimum never falls as ``x`` grows. It is the series of ``|x| / 2^h <= 3/4``, squared
    ``h`` times (at most 10), and its inverse for ``x < 0``.
    """
    if x >= 710:
        return OVER, OVER
    if x <= -746:
        return Fraction(0), UNDER
    y, halvings = abs(x), 0
    while y > Fraction(3, 4):
        y, halvings = y / 2, halvings + 1
    low, high = series(y, n, EXP, False)
    for _ in range(halvings):
        low, high = low * low >> n, -(-high * high >> n)
    if x < 0:
        return Fraction(1 << n, high), Fraction(1 << n, low)
    return min(Fraction(low, 1 << n), OVER), min(Fraction(high, 1 << n), OVER)


@lru_cache(maxsize=64)
def pi_bounds(n: int) -> Bounds:
    """``pi = 4 (atan(1/2) + atan(1/3))``, both by the series, since ``arctan`` itself uses ``pi`` above 1/2."""
    return times(4, plus(odd(Fraction(1, 2), n, ODD, True), odd(Fraction(1, 3), n, ODD, True)))


def arctan(z: Fraction, n: int) -> Bounds:
    """``atan z``: odd; ``pi/4 + atan((z - 1) / (z + 1))`` above 1/2; else the series.

    Above 3 the rule for more than 1/2 applies twice, the second time to ``-1/z``, which gives ``pi/2 - atan(1/z)``.
    """
    if z < 0:
        return times(-1, arctan(-z, n))
    if z > Fraction(1, 2):
        return plus(times(Fraction(1, 4), pi_bounds(n)), arctan((z - 1) / (z + 1), n))
    return odd(z, n, ODD, True)


def circle(x: Fraction, n: int) -> list[Bounds]:
    """``sin``, ``cos``, ``-sin``, ``-cos`` of the rest, turned so that the first is ``sin x`` and the second ``cos x``.

    The rest is ``x - k pi/2``, with ``pi`` to as many bits more as the whole part of ``x`` has. ``r = x - k pi_low/2`` is at most
    ``pi_low/4`` in size, and the rest is within ``w = |k| (pi_high - pi_low) / 2`` of it; ``sin`` and ``cos`` change no faster
    than their argument, so their bounds at ``r``, widened by ``w``, hold those of the rest.
    """
    pi_low, pi_high = pi_bounds(n + (abs(x.numerator) // x.denominator).bit_length())
    k = (x * 2 / pi_low + Fraction(1, 2)).__floor__()
    r, w = x - k * pi_low / 2, abs(k) * (pi_high - pi_low) / 2
    sine, cosine = ((a - w, b + w) for a, b in (odd(r, n, SIN, True), between(r * r, n, COS, True)))
    turns = [sine, cosine, times(-1, sine), times(-1, cosine)]
    return turns[k % 4 :] + turns[: k % 4]


# --- The functions ------------------------------------------------------------------------------


def sqrt(x: Fraction, nearest: Nearest) -> Any:
    """A point half way between two doubles near the root is a multiple of 2^-m of ``root(x, 55)``, so none lies strictly
    between its ends: their middle rounds as the root does, and an exact root is rounded itself, half to even."""
    return None if x < 0 else nearest(sum(root(x, 55)) / 2)


def log(x: Fraction, base: Fraction | None, nearest: Nearest) -> Any:
    """``ln x``, or ``ln x / ln base``; ``base`` is above 0 and not 1. Of 1 it is exactly 0.

    The quotient may be rational, but never half way between two doubles. In lowest terms ``p/q`` it has ``x^q = base^p``, so
    ``x = c^p`` and ``base = c^q`` for a fraction ``c`` other than 1: ``|p|`` is at most the bit length of ``x``, and ``q`` that
    of ``base``. Both are below 1100, and half way needs ``|p| >= 2^53`` or ``q >= 2^1075``.
    """
    if x <= 0:
        return None
    if base is None:
        return rounded(lambda n: ln(x, n), nearest)
    return rounded(lambda n: quotient(ln(x, n), ln(base, n)), nearest)


def exp(x: Fraction, nearest: Nearest) -> Any:
    return rounded(lambda n: e_to(x, n), nearest)


def power(x: Fraction, y: Fraction, nearest: Nearest) -> Any:
    """``x^y`` as reals.

    A rational power may lie half way between two doubles (``3^34``), so it is rounded from its exact value. With ``x > 0`` and
    ``y = p / 2^j`` in lowest terms it is rational just when ``x`` is the ``2^j``-th power of a fraction ``c``, and it is ``c^p``.
    A point half way has no numerator or denominator above 2^1150. The bits of ``c`` are those of its numerator less 1 and those
    of its denominator less 1; when ``|p|`` times them passes 2300, ``c^p`` has one, so it is not half way. Such a power and an
    irrational one are ``e^(y ln x)``, which decides an overflow or an underflow before it sums the series of ``exp``.
    """
    if y == 0:
        return nearest(Fraction(1))
    if x == 0:
        return None if y < 0 else 0.0
    sign = 1
    if x < 0:
        if y.denominator != 1:
            return None
        x, sign = -x, -1 if y.numerator % 2 else 1
    if x == 1:
        return nearest(Fraction(sign))
    c, q = x, y.denominator
    while q > 1:  # at most 11 roots: each halves the bits, and c is never 1
        r = Fraction(isqrt(c.numerator), isqrt(c.denominator))
        if r * r != c:
            break
        c, q = r, q // 2
    if q == 1 and abs(y.numerator) * (c.numerator.bit_length() + c.denominator.bit_length() - 2) <= 2300:
        return unsigned(nearest(sign * c**y.numerator))
    return rounded(lambda n: times(sign, increasing(e_to, times(y, ln(x, n)), n)), nearest)


def sin(x: Fraction, nearest: Nearest) -> Any:
    return rounded(lambda n: circle(x, n)[0], nearest)


def cos(x: Fraction, nearest: Nearest) -> Any:
    return rounded(lambda n: circle(x, n)[1], nearest)


def tan(x: Fraction, nearest: Nearest) -> Any:
    return rounded(lambda n: quotient(*circle(x, n)[:2]), nearest)


def atan(x: Fraction, nearest: Nearest) -> Any:
    return rounded(lambda n: arctan(x, n), nearest)


def arcsine(x: Fraction, n: int) -> Bounds:
    """``asin x = 2 atan(x / (1 + sqrt(1 - x^2)))``, for ``-1 <= x <= 1``."""
    low, high = root(1 - x * x, n)
    return times(2, increasing(arctan, times(x, (1 / (1 + high), 1 / (1 + low))), n))


def asin(x: Fraction, nearest: Nearest) -> Any:
    if not -1 <= x <= 1:
        return None
    return rounded(lambda n: arcsine(x, n), nearest)


def acos(x: Fraction, nearest: Nearest) -> Any:
    """``pi/2 - asin x``.

    Of 1 it is 0, which the bounds hold from both sides, as far apart as those of ``pi``: they round to -0.0 and 0.0 once that
    is under 2^-1075, at ``n = 1280``.
    """
    if not -1 <= x <= 1:
        return None
    return rounded(lambda n: plus(times(Fraction(1, 2), pi_bounds(n)), times(-1, arcsine(x, n))), nearest)


def atan2(y: Fraction, x: Fraction, nearest: Nearest) -> Any:
    """The angle of the point (x, y): ``atan(y/x)``, turned by ``pi`` towards ``y`` where ``x < 0``; ``pi/2`` where ``x = 0``."""
    turn = -1 if y < 0 else 1
    if x == 0:
        return 0.0 if y == 0 else rounded(lambda n: times(Fraction(turn, 2), pi_bounds(n)), nearest)
    if x > 0:
        return rounded(lambda n: arctan(y / x, n), nearest)
    return rounded(lambda n: plus(times(turn, pi_bounds(n)), arctan(y / x, n)), nearest)
