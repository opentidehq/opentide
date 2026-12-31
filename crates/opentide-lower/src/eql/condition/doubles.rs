//! A whole number beside a double. Elasticsearch compares the two as doubles, and the
//! module exactly: they say the same where one of them is below 2^53.
//!
//! Only ghost code: a normal build has none of it.
use super::kinds::{lemma_two_to_above, lemma_two_to_add};
use crate::eql::meaning::Asked;
use crate::eql::meaning::conditions::{
    bits_of, is_order, meets, one_stands, order_of, ordered, past_doubles, past_whole, same,
    units_ordered,
};
use crate::eql::meaning::values::{as_double, is_numeric, place_of, signed_zero, with_zero};
use crate::indexed::{compared, op_of};
use crate::told::{one_meets, plain, there};
use opentide_eql::reading::Sign;
use opentide_semantics::canonical::{by_units, utf16};
use opentide_semantics::module::Op;
use opentide_semantics::number::{doublings, nearest, nearest_size, rounded};
use opentide_semantics::test::compare;
use opentide_semantics::value::{
    Key, Order, Text, Value, key, keys, listed, numbers, one, rank, scaled, texts, then, two_to,
};
use opentide_semantics::words::{Case, Half};
use vstd::prelude::*;

verus! {

/// The bits of -0.0, and the sign of a double.
pub(super) spec const SIGN: u64 = 0x8000_0000_0000_0000u64;

/// The size of a double from its bits, in units of 2^-1074.
spec fn size_of(bits: nat) -> nat {
    let power = bits / two_to(52);
    let digits = bits % two_to(52);
    if power == 0 {
        digits
    } else {
        (two_to(52) + digits) * two_to((power - 1) as nat)
    }
}

/// How far a number is from 0 where it is a key.
pub(super) open spec fn key_of(v: Value) -> int {
    key(v)->Number_0
}

/// The place of a number, where both zeros are one.
pub(super) open spec fn flat(v: Value) -> int {
    if v == Value::Real(SIGN) {
        0
    } else {
        as_double(v)
    }
}

/// Whether two numbers stand to each other as two others do.
pub(super) open spec fn alike_placed(a: int, b: int, x: int, y: int) -> bool {
    (a < b) == (x < y) && (a == b) == (x == y)
}

/// What a double is worth in its bits.
proof fn lemma_scaled(bits: u64)
    ensures
        bits < SIGN ==> scaled(bits) == size_of(bits as nat),
        bits >= SIGN ==> scaled(bits) == -(size_of((bits - SIGN) as nat) as int),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let n = bits as nat;
    if bits < SIGN {
        assert(n / two_to(63) == 0);
        assert(n / two_to(52) < 2048);
    } else {
        let m = (bits - SIGN) as nat;
        assert(n / two_to(63) == 1);
        assert(n / 0x10_0000_0000_0000 == m / 0x10_0000_0000_0000 + 2048);
        assert(n % 0x10_0000_0000_0000 == m % 0x10_0000_0000_0000);
        assert(m / 0x10_0000_0000_0000 < 2048);
    }
}

/// 2 to a greater power is greater.
proof fn lemma_powers(a: nat, b: nat)
    requires
        a <= b,
    ensures
        0 < two_to(a) <= two_to(b),
{
    lemma_two_to_add((b - a) as nat, a);
    lemma_two_to_above(a);
    lemma_two_to_above((b - a) as nat);
    let (x, y) = (two_to((b - a) as nat), two_to(a));
    assert(x * y >= y) by (nonlinear_arith)
        requires
            x >= 1,
    ;
}

/// A greater double is a greater number.
proof fn lemma_size_grows(a: nat, b: nat)
    requires
        a < b,
    ensures
        size_of(a) < size_of(b),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let (p, d) = (a / whole, a % whole);
    let (r, e) = (b / whole, b % whole);
    assert(p <= r);
    if p == r {
        assert(d < e);
        if p > 0 {
            let x = two_to((p - 1) as nat);
            lemma_two_to_above((p - 1) as nat);
            assert((whole + d) * x < (whole + e) * x) by (nonlinear_arith)
                requires
                    x > 0,
                    d < e,
            ;
        }
    } else {
        let y = two_to((r - 1) as nat);
        lemma_two_to_above((r - 1) as nat);
        assert((whole + e) * y >= whole * y) by (nonlinear_arith);
        if p == 0 {
            assert(whole * y >= whole) by (nonlinear_arith)
                requires
                    y >= 1,
            ;
        } else {
            let x = two_to((p - 1) as nat);
            lemma_two_to_above((p - 1) as nat);
            lemma_powers(p, (r - 1) as nat);
            assert(two_to(p) == 2 * x);
            assert((whole + d) * x < (2 * whole) * x) by (nonlinear_arith)
                requires
                    x > 0,
                    d < whole,
            ;
            assert((2 * whole) * x == whole * (2 * x)) by (nonlinear_arith);
            assert(whole * (2 * x) <= whole * y) by (nonlinear_arith)
                requires
                    2 * x <= y,
            ;
        }
    }
}

/// What the doublings of a number come to: it is below 2^53 of the last, and not
/// below 2^52 of it where there is one.
proof fn lemma_doublings(n: nat, d: nat)
    requires
        d > 0,
    ensures
        n < two_to(53) * (d * two_to(doublings(n, d))),
        doublings(n, d) > 0 ==> n >= two_to(52) * (d * two_to(doublings(n, d))),
    decreases n - d,
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(0) == 1);
    let most = two_to(53);
    if n < most * d || n < 2 * d {
        assert(most * d >= 2 * d) by (nonlinear_arith)
            requires
                most >= 2,
        ;
        assert(d * 1 == d);
    } else {
        lemma_doublings(n, 2 * d);
        let more = doublings(n, 2 * d);
        let x = two_to(more);
        assert(two_to(1 + more) == 2 * x);
        assert((2 * d) * x == d * (2 * x)) by (nonlinear_arith);
        if more == 0 {
            assert(two_to(52) * (d * 2) == most * d) by (nonlinear_arith)
                requires
                    most == 2 * two_to(52),
            ;
        }
    }
}

/// What the nearest double of a whole number is made of: `s` = `power * 2^52 + r`.
proof fn lemma_nearest_parts(n: nat) -> (parts: (nat, int))
    ensures
        ({
            let (p, r) = parts;
            let units = n * two_to(1074);
            &&& nearest_size(n, 1) == p * two_to(52) + r
            &&& p == doublings(units, 1)
            &&& r == rounded(units as int, two_to(p) as int, Half::Even)
            &&& units < two_to(53) * two_to(p)
            &&& p > 0 ==> units >= two_to(52) * two_to(p) && r >= two_to(52)
            &&& 0 <= r <= two_to(53)
        }),
{
    let units = n * two_to(1074);
    let p = doublings(units, 1);
    let x = two_to(p);
    lemma_doublings(units, 1);
    lemma_two_to_above(p);
    assert(1 * x == x);
    let r = rounded(units as int, x as int, Half::Even);
    let q = units as int / x as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(units as int, x as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(units as int, x as int);
    assert(q >= 0) by {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(units as int, x as int);
    }
    assert(q < two_to(53)) by (nonlinear_arith)
        requires
            units == x * q + units as int % x as int,
            units as int % x as int >= 0,
            units < two_to(53) * x,
            x > 0,
    ;
    if p > 0 {
        assert(q >= two_to(52)) by (nonlinear_arith)
            requires
                units == x * q + units as int % x as int,
                units as int % (x as int) < x,
                units >= two_to(52) * x,
                x > 0,
        ;
    }
    assert(r == q || r == q + 1);
    (p, r)
}

/// A whole number below 2^53 is a double.
proof fn lemma_small(n: nat)
    requires
        n < two_to(53),
    ensures
        nearest_size(n, 1) < 1076 * two_to(52),
        size_of(nearest_size(n, 1)) == n * two_to(1074),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 2 * whole);
    let unit = two_to(1074);
    let units = n * unit;
    lemma_two_to_above(1074);
    let (p, r) = lemma_nearest_parts(n);
    let x = two_to(p);
    lemma_two_to_above(p);
    assert(units < two_to(53) * unit) by (nonlinear_arith)
        requires
            units == n * unit,
            n < two_to(53),
            unit > 0,
    ;
    if p > 1074 {
        lemma_powers(1075, p);
        assert(two_to(1075) == 2 * unit);
        assert(whole * x >= whole * (2 * unit)) by (nonlinear_arith)
            requires
                x >= 2 * unit,
        ;
        assert(whole * (2 * unit) == (2 * whole) * unit) by (nonlinear_arith);
        assert(false);
    }
    let more = two_to((1074 - p) as nat);
    lemma_two_to_add((1074 - p) as nat, p);
    let k = n * more;
    assert(units == k * x) by (nonlinear_arith)
        requires
            units == n * unit,
            unit == more * x,
            k == n * more,
    ;
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(k as int, x as int);
    assert(k as int * x as int == x as int * k as int) by (nonlinear_arith);
    assert(units as int / x as int == k);
    assert(r == k) by {
        assert(units as int - k * x == 0);
    }
    assert(k < two_to(53)) by (nonlinear_arith)
        requires
            k * x < two_to(53) * x,
            x > 0,
    ;
    let s = nearest_size(n, 1);
    if p == 0 {
        assert(two_to(0) == 1);
        assert(k == units);
        if n > 0 {
            lemma_powers(53, 1074);
            assert(n * unit >= unit) by (nonlinear_arith)
                requires
                    n >= 1,
            ;
        }
        assert(n == 0);
        assert(0 * unit == 0) by (nonlinear_arith);
        assert(s == 0);
    } else {
        let digits = (r - whole) as nat;
        assert(s == (p + 1) * whole + digits) by (nonlinear_arith)
            requires
                s == p * whole + r,
                r == whole + digits,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            s as int,
            whole as int,
            (p + 1) as int,
            digits as int,
        );
        assert(size_of(s) == (whole + digits) * x);
    }
}

/// One of 2^53 or more has a double that is no smaller, and one without a double is
/// beyond all of them.
proof fn lemma_large(n: nat)
    requires
        n >= two_to(53),
    ensures
        nearest_size(n, 1) >= 1076 * two_to(52),
        n * two_to(1074) >= size_of(1076 * two_to(52)),
        nearest_size(n, 1) >= 2047 * two_to(52) ==> n >= two_to(63),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 2 * whole);
    let unit = two_to(1074);
    let units = n * unit;
    lemma_two_to_above(1074);
    let (p, r) = lemma_nearest_parts(n);
    let x = two_to(p);
    assert(units >= two_to(53) * unit) by (nonlinear_arith)
        requires
            units == n * unit,
            n >= two_to(53),
    ;
    if p < 1075 {
        lemma_powers(p, 1074);
        assert(two_to(53) * x <= two_to(53) * unit) by (nonlinear_arith)
            requires
                x <= unit,
        ;
        assert(false);
    }
    assert(p * whole + r >= 1076 * whole) by (nonlinear_arith)
        requires
            p >= 1075,
            r >= whole,
    ;
    let least = 1076 * whole;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        least as int,
        whole as int,
        1076,
        0,
    );
    assert(two_to(1075) == 2 * unit);
    assert(size_of(least) == whole * (2 * unit));
    assert(whole * (2 * unit) == (2 * whole) * unit) by (nonlinear_arith);
    if nearest_size(n, 1) >= 2047 * whole && n < two_to(63) {
        assert(p >= 2045) by (nonlinear_arith)
            requires
                p * whole + r >= 2047 * whole,
                r <= 2 * whole,
                whole > 0,
        ;
        lemma_powers(1137, p);
        lemma_two_to_add(63, 1074);
        assert(x >= two_to(63) * unit);
        assert(whole * x >= x) by (nonlinear_arith)
            requires
                whole >= 1,
        ;
        assert(n * unit < two_to(63) * unit) by (nonlinear_arith)
            requires
                n < two_to(63),
                unit > 0,
        ;
        assert(false);
    }
}

/// The place of a whole number, by its size.
proof fn lemma_double_of(n: int)
    ensures
        ({
            let size = nearest_size(
                (if n < 0 {
                    -n
                } else {
                    n
                }) as nat,
                1,
            );
            if size >= 2047 * two_to(52) {
                nearest(n, 1) is None && as_double(Value::Int(n)) == n
            } else {
                &&& nearest(n, 1) is Some
                &&& n >= 0 ==> as_double(Value::Int(n)) == size && bits_of(Value::Int(n)) == size
                &&& n < 0 ==> as_double(Value::Int(n)) == -size - 1 && bits_of(Value::Int(n))
                    == 0x8000_0000_0000_0000 + size
            }
        }),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
}

/// Whether a number is one that is compared the same exactly and as a double.
pub(super) open spec fn is_small(v: Value) -> bool {
    match v {
        Value::Int(n) => -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000,
        Value::Real(bits) => !past_whole(bits),
        _ => false,
    }
}

/// A whole number that is not past 2^53 as a double is below it.
pub(super) proof fn lemma_small_whole(n: int)
    requires
        -0x8000_0000_0000_0000 <= n < 0x8000_0000_0000_0000,
        !past_whole(bits_of(Value::Int(n))),
    ensures
        is_small(Value::Int(n)),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let m = (if n < 0 {
        -n
    } else {
        n
    }) as nat;
    if m >= two_to(53) {
        lemma_large(m);
        lemma_double_of(n);
        let size = nearest_size(m, 1);
        assert(size >= 0x4340_0000_0000_0000);
        if size >= 2047 * two_to(52) {
            assert(m == two_to(63));
            lemma_nearest_most();
        }
        let bits = bits_of(Value::Int(n));
        assert(bits % 0x8000_0000_0000_0000u64 == size);
    }
}

/// The least whole number has a double.
proof fn lemma_nearest_most()
    ensures
        nearest_size(two_to(63), 1) < 2047 * two_to(52),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let (p, r) = lemma_nearest_parts(two_to(63));
    lemma_two_to_add(63, 1074);
    if p > 1137 {
        lemma_powers(1137, p);
        lemma_two_to_above(1137);
        let (x, y) = (two_to(p), two_to(1137));
        assert(whole * x > y) by (nonlinear_arith)
            requires
                whole >= 2,
                x >= y > 0,
        ;
        assert(false);
    }
    assert(p * whole + r < 2047 * whole) by (nonlinear_arith)
        requires
            p <= 1137,
            r <= 2 * whole,
            whole > 0,
    ;
}

/// A whole number and a double, neither below 0.
proof fn lemma_beside_above(n: nat, b: nat)
    requires
        b < 0x8000_0000_0000_0000,
        n < two_to(53) || b < 1076 * two_to(52),
    ensures
        ({
            let size = nearest_size(n, 1);
            let place = if size >= 2047 * two_to(52) {
                n
            } else {
                size
            };
            alike_placed((n * two_to(1074)) as int, size_of(b) as int, place as int, b as int)
        }),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let size = nearest_size(n, 1);
    if n < two_to(53) {
        lemma_small(n);
        if size < b {
            lemma_size_grows(size, b);
        } else if b < size {
            lemma_size_grows(b, size);
        }
    } else {
        lemma_large(n);
        lemma_size_grows(b, 1076 * two_to(52));
    }
}

/// A whole number beside a double, of which one is below 2^53.
proof fn lemma_mixed(n: int, bits: u64)
    requires
        is_small(Value::Int(n)) || is_small(Value::Real(bits)),
    ensures
        alike_placed(n * two_to(1074), scaled(bits), flat(Value::Int(n)), flat(Value::Real(bits))),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    let unit = two_to(1074);
    lemma_two_to_above(1074);
    let below = bits >= SIGN;
    let b = (if below {
        bits - SIGN
    } else {
        bits as int
    }) as nat;
    let m = (if n < 0 {
        -n
    } else {
        n
    }) as nat;
    assert(bits % SIGN == b);
    lemma_scaled(bits);
    lemma_double_of(n);
    assert(1076 * two_to(52) == 0x4340_0000_0000_0000);
    if m < two_to(53) {
        lemma_small(m);
    } else {
        lemma_large(m);
        assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    }
    lemma_beside_above(m, b);
    assert(size_of(0) == 0);
    if b > 0 {
        lemma_size_grows(0, b);
    }
    lemma_small(0);
    if nearest_size(0, 1) > 0 {
        lemma_size_grows(0, nearest_size(0, 1));
        assert(0 * unit == 0) by (nonlinear_arith);
    }
    assert(n < 0 ==> n * unit == -(m * unit)) by (nonlinear_arith)
        requires
            n < 0 ==> m == -n,
    ;
    assert(n >= 0 ==> n * unit == m * unit) by (nonlinear_arith)
        requires
            n >= 0 ==> m == n,
    ;
    assert(m > 0 ==> m * unit > 0) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(0 * unit == 0) by (nonlinear_arith);
}

/// Two doubles.
proof fn lemma_reals(a: u64, b: u64)
    ensures
        alike_placed(scaled(a), scaled(b), flat(Value::Real(a)), flat(Value::Real(b))),
{
    lemma_scaled(a);
    lemma_scaled(b);
    let of = |x: u64|
        (if x >= SIGN {
            x - SIGN
        } else {
            x as int
        }) as nat;
    let (x, y) = (of(a), of(b));
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(size_of(0) == 0);
    if x > 0 {
        lemma_size_grows(0, x);
    }
    if y > 0 {
        lemma_size_grows(0, y);
    }
    if x < y {
        lemma_size_grows(x, y);
    } else if y < x {
        lemma_size_grows(y, x);
    }
}

/// Two numbers stand to each other exactly as they do as doubles, but for the sign of
/// a zero, where they are two whole numbers, two doubles, or one of them is small.
pub(super) proof fn lemma_numbers_stand(a: Value, b: Value)
    requires
        is_numeric(a),
        is_numeric(b),
        a is Real && b is Real || !(a is Int && b is Int) && (is_small(a) || is_small(b)),
    ensures
        alike_placed(key_of(a), key_of(b), flat(a), flat(b)),
{
    match (a, b) {
        (Value::Int(n), Value::Real(bits)) => lemma_mixed(n, bits),
        (Value::Real(bits), Value::Int(n)) => lemma_mixed(n, bits),
        (Value::Real(x), Value::Real(y)) => lemma_reals(x, y),
        _ => {},
    }
}

/// Two whole numbers.
pub(super) proof fn lemma_wholes_stand(a: int, b: int)
    ensures
        alike_placed(key_of(Value::Int(a)), key_of(Value::Int(b)), a, b),
{
    lemma_two_to_above(1074);
    let unit = two_to(1074);
    assert((a * unit < b * unit) == (a < b) && (a * unit == b * unit) == (a == b))
        by (nonlinear_arith)
        requires
            unit > 0,
    ;
}

// What a test of the module says of a computed value --------------------------
/// Whether a literal is of a kind that a script compares.
pub(super) open spec fn is_plain(v: Value) -> bool {
    v is Int || v is Real || v is Str || v is Bool
}

/// Whether two keys stand as an operator says.
pub(super) open spec fn by_op(op: Op, a: Key, b: Key) -> bool {
    match op {
        Op::Eq => a == b,
        Op::Lt => rank(a) == rank(b) && keys(a, b) is Before,
        Op::Le => rank(a) == rank(b) && !(keys(a, b) is After),
        Op::Gt => rank(a) == rank(b) && keys(a, b) is After,
        Op::Ge => rank(a) == rank(b) && !(keys(a, b) is Before),
        _ => false,
    }
}

proof fn lemma_settled(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_settled(items[0]);
        }
    }
}

/// One value beside a literal.
proof fn lemma_one_compared(q: Asked, op: Op, a: Value, b: Value)
    requires
        is_plain(b),
        op == Op::Eq || op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        compare(q.env, q.own, plain(op, Case::Exact), a, b) is True == (there(one(a)) && by_op(
            op,
            key(one(a)),
            key(b),
        )),
{
    lemma_settled(a);
    assert(one(b) == b);
}

/// The module's test of a value and a literal says so of one of its values.
pub(super) proof fn lemma_compared(q: Asked, op: Op, x: Value, b: Value)
    requires
        is_plain(b),
        op == Op::Eq || op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        compared(q.env, q.own, op, x, b) == exists|i: int|
            0 <= i < listed(one(x)).len() && {
                let a = one(#[trigger] listed(one(x))[i]);
                there(a) && by_op(op, key(a), key(b))
            },
{
    let all = listed(one(x));
    let given = seq![b];
    assert forall|i: int| 0 <= i < all.len() implies compare(
        q.env,
        q.own,
        plain(op, Case::Exact),
        #[trigger] all[i],
        given[0],
    ) is True == (there(one(all[i])) && by_op(op, key(one(all[i])), key(b))) by {
        lemma_one_compared(q, op, all[i], b);
    }
}

/// The units of a text are those of its first character and of the rest.
proof fn lemma_units_first(s: Text)
    requires
        s.len() > 0,
    ensures
        utf16(s) == utf16(seq![s[0]]) + utf16(s.skip(1)),
        utf16(seq![s[0]]) == if (s[0] as int) < 0x10000 {
            seq![s[0] as int]
        } else {
            seq![0xd800 + (s[0] as int - 0x10000) / 0x400, 0xdc00 + (s[0] as int - 0x10000) % 0x400]
        },
{
    let units = |c: char|
        {
            let n = c as int;
            if n < 0x10000 {
                seq![n]
            } else {
                seq![0xd800 + (n - 0x10000) / 0x400, 0xdc00 + (n - 0x10000) % 0x400]
            }
        };
    let first = seq![s[0]];
    assert(first.map_values(units) =~= seq![units(s[0])]);
    reveal_with_fuel(Seq::flatten, 3);
    assert(utf16(first) =~= units(s[0])) by {
        assert(seq![units(s[0])].drop_first() =~= Seq::<Seq<int>>::empty());
    }
    assert(s.map_values(units).drop_first() =~= s.skip(1).map_values(units));
    assert(s.map_values(units).first() == units(s[0]));
}

/// Beside a text with no character of U+E000 or above, the order of UTF-16 units is that
/// of code points.
proof fn lemma_unit_order(a: Text, b: Text)
    requires
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]) as int <= 0xDFFF,
    ensures
        by_units(utf16(a), utf16(b)) == texts(a, b),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_units_first(a);
    } else {
        assert(utf16(a) =~= Seq::empty());
    }
    if b.len() > 0 {
        lemma_units_first(b);
    } else {
        assert(utf16(b) =~= Seq::empty());
    }
    if a.len() > 0 && b.len() > 0 {
        let (c, d) = (a[0] as int, b[0] as int);
        let (x, y) = (utf16(a), utf16(b));
        assert(d < 0xD800);
        assert(y[0] == d);
        if c == d {
            assert(x.skip(1) =~= utf16(a.skip(1)));
            assert(y.skip(1) =~= utf16(b.skip(1)));
            lemma_unit_order(a.skip(1), b.skip(1));
        } else {
            assert(x[0] != y[0]);
        }
    } else if a.len() == 0 && b.len() > 0 {
        assert(utf16(b).len() > 0);
    } else if a.len() > 0 {
        assert(utf16(a).len() > 0);
    }
}

/// Whether a value is 0, whichever.
pub(super) open spec fn is_zero_value(v: Value) -> bool {
    v == Value::Int(0) || v == Value::Real(0u64) || v == Value::Real(SIGN)
}

/// What the module has for a literal: it has one zero.
pub(super) open spec fn one_zero(v: Value) -> Value {
    if v == Value::Real(SIGN) {
        Value::Real(0u64)
    } else {
        v
    }
}

/// Whether the sign a script carries, where it carries one, is that of what it computes,
/// `minus`: it is carried beside a zero, and what has none is no minus zero.
pub(super) open spec fn carries(zeros: Option<bool>, minus: bool, v: Value) -> bool {
    if is_zero_value(v) {
        zeros == Some(minus) || zeros is None && !minus
    } else {
        zeros is None
    }
}

/// Whether a literal is one that a script's value is compared with exactly. In an order, a
/// text is where no character of it stands otherwise in Java's.
pub(super) open spec fn is_followed(sign: Sign, v: Value) -> bool {
    &&& is_plain(v)
    &&& !past_doubles(v)
    &&& v matches Value::Int(n) ==> -0x8000_0000_0000_0000 <= n < 0x8000_0000_0000_0000
    &&& is_order(sign) && v is Str ==> forall|i: int|
        0 <= i < v->Str_0.len() ==> (#[trigger] v->Str_0[i]) as int <= 0xDFFF
}

/// What the module asks of a value for `==`.
pub(super) open spec fn equal_asked(is: bool, zeros: Option<bool>, v: Value) -> bool {
    match zeros {
        Some(below) => is && below == (v == Value::Real(SIGN)),
        None => is && v != Value::Real(SIGN),
    }
}

/// Whether Java's minus zero makes an order another one than the module's.
pub(super) open spec fn is_parted(sign: Sign, minus: bool) -> bool {
    if minus {
        sign is Le || sign is Gt
    } else {
        sign is Lt || sign is Ge
    }
}

/// What the module asks of a value for an order.
pub(super) open spec fn order_asked(
    is: spec_fn(Op) -> bool,
    zeros: Option<bool>,
    sign: Sign,
    v: Value,
) -> bool {
    let below = sign is Lt || sign is Le;
    if !is_parted(sign, v == Value::Real(SIGN)) {
        is(op_of(order_of(sign)))
    } else {
        match zeros {
            Some(under) => is(
                if below {
                    Op::Lt
                } else {
                    Op::Gt
                },
            ) || is(Op::Eq) && under == below,
            None => is(
                if below {
                    Op::Lt
                } else {
                    Op::Ge
                },
            ),
        }
    }
}

/// How a number stands to a literal, by their places.
proof fn lemma_number_beside(a: Value, v: Value)
    requires
        is_numeric(a),
        is_numeric(v),
        is_followed(Sign::Eq, v),
    ensures
        key(a) == Key::Number(key_of(a)),
        key(one_zero(v)) == Key::Number(key_of(one_zero(v))),
        a is Int && v is Int ==> alike_placed(key_of(a), key_of(v), a->Int_0, v->Int_0),
        !(a is Int && v is Int) ==> alike_placed(key_of(a), key_of(one_zero(v)), flat(a), flat(v)),
        flat(one_zero(v)) == flat(v),
        is_zero_value(a) <==> flat(a) == 0,
        is_zero_value(v) <==> flat(v) == 0,
{
    let b = one_zero(v);
    if v is Int {
        lemma_small_whole(v->Int_0);
    }
    assert(is_small(b)) by {
        if v == Value::Real(SIGN) {
            assert(!past_whole(0u64));
        }
    }
    assert(flat(Value::Real(0u64)) == 0);
    match (a, v) {
        (Value::Int(x), Value::Int(y)) => lemma_wholes_stand(x, y),
        _ => lemma_numbers_stand(a, b),
    }
    lemma_no_place(a);
    lemma_no_place(v);
}

/// Every zero has one key.
proof fn lemma_nought_key()
    ensures
        key_of(Value::Int(0)) == key_of(Value::Real(0u64)),
{
    lemma_scaled(0u64);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(size_of(0) == 0);
    assert(0 * two_to(1074) == 0) by (nonlinear_arith);
}

/// Only a zero has the place of a zero.
proof fn lemma_no_place(v: Value)
    requires
        is_numeric(v),
    ensures
        is_zero_value(v) <==> flat(v) == 0,
{
    if let Value::Int(n) = v {
        lemma_mixed(n, 0u64);
        lemma_wholes_stand(n, 0);
        lemma_scaled(0u64);
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        assert(size_of(0) == 0);
        assert(key_of(Value::Int(0)) == 0) by {
            assert(0 * two_to(1074) == 0) by (nonlinear_arith);
        }
    }
}

/// What the module asks of one value, `is` saying which of its tests hold.
pub(super) open spec fn asks_so(
    is: spec_fn(Op) -> bool,
    zeros: Option<bool>,
    sign: Sign,
    v: Value,
) -> bool {
    if is_order(sign) {
        order_asked(is, zeros, sign, v)
    } else {
        equal_asked(is(Op::Eq), zeros, v)
    }
}

/// One computed value beside a literal: what Elasticsearch says is what the module asks.
proof fn lemma_one_stands(
    q: Asked,
    a: Value,
    minus: bool,
    zeros: Option<bool>,
    sign: Sign,
    v: Value,
)
    requires
        is_followed(sign, v),
        carries(zeros, minus, v),
        one(a) == a,
    ensures
        one_stands(q, signed_zero(a, minus), sign, v) == asks_so(
            |op: Op| there(a) && by_op(op, key(a), key(one_zero(v))),
            zeros,
            sign,
            v,
        ),
{
    if is_numeric(a) && is_numeric(v) {
        lemma_number_stands(q, a, minus, zeros, sign, v);
    } else {
        lemma_other_stands(q, a, minus, zeros, sign, v);
    }
}

/// The same of two numbers.
#[verifier::spinoff_prover]
proof fn lemma_number_stands(
    q: Asked,
    a: Value,
    minus: bool,
    zeros: Option<bool>,
    sign: Sign,
    v: Value,
)
    requires
        is_followed(sign, v),
        carries(zeros, minus, v),
        is_numeric(a),
        is_numeric(v),
    ensures
        one_stands(q, signed_zero(a, minus), sign, v) == asks_so(
            |op: Op| there(a) && by_op(op, key(a), key(one_zero(v))),
            zeros,
            sign,
            v,
        ),
{
    let c = signed_zero(a, minus);
    let b = one_zero(v);
    lemma_number_beside(a, v);
    if v is Int {
        lemma_number_beside(Value::Real(0u64), v);
        lemma_wholes_stand(0, v->Int_0);
        lemma_nought_key();
    }
    lemma_places(c, v);
    let (x, y) = (key_of(a), key_of(b));
    assert(rank(key(a)) == rank(key(b)));
    assert(keys(key(a), key(b)) == numbers(x, y));
    assert(there(a));
    if !is_zero_value(a) {
        assert(c == a);
    } else {
        assert(is_zero_value(c));
        assert(flat(a) == 0);
    }
    if is_zero_value(v) {
        assert(flat(v) == 0);
    }
}

/// The same of values that are not two numbers.
#[verifier::spinoff_prover]
proof fn lemma_other_stands(
    q: Asked,
    a: Value,
    minus: bool,
    zeros: Option<bool>,
    sign: Sign,
    v: Value,
)
    requires
        is_followed(sign, v),
        carries(zeros, minus, v),
        one(a) == a,
        !(is_numeric(a) && is_numeric(v)),
    ensures
        one_stands(q, signed_zero(a, minus), sign, v) == asks_so(
            |op: Op| there(a) && by_op(op, key(a), key(one_zero(v))),
            zeros,
            sign,
            v,
        ),
{
    let c = signed_zero(a, minus);
    let b = one_zero(v);
    assert(is_numeric(c) == is_numeric(a));
    lemma_no_single(a);
    match (a, v) {
        (Value::Str(x), Value::Str(y)) => {
            if is_order(sign) {
                lemma_unit_order(x, y);
            }
            reveal(units_ordered);
            assert(keys(key(a), key(b)) == texts(x, y));
        },
        (Value::Bool(_), Value::Bool(_)) => {},
        _ => {
            assert(rank(key(a)) != rank(key(b)));
        },
    }
}

/// What a value comes to is no list of one.
proof fn lemma_no_single(of: Value)
    ensures
        one(of) matches Value::List(items) ==> items.len() != 1,
    decreases of,
{
    if let Value::List(items) = of {
        if items.len() == 1 {
            lemma_no_single(items[0]);
        }
    }
}

/// The place of a number that is minus zero is just before that of 0.
proof fn lemma_places(c: Value, v: Value)
    requires
        is_numeric(c),
        is_numeric(v),
    ensures
        c == Value::Real(SIGN) ==> as_double(c) == -1,
        is_zero_value(c) && c != Value::Real(SIGN) ==> as_double(c) == 0,
        is_zero_value(v) && v != Value::Real(SIGN) ==> as_double(v) == 0,
        v == Value::Real(SIGN) ==> as_double(v) == -1,
        !is_zero_value(c) ==> as_double(c) == flat(c) && (as_double(c) > 0 || as_double(c) < -1),
        !is_zero_value(v) ==> as_double(v) == flat(v) && (as_double(v) > 0 || as_double(v) < -1),
{
    lemma_no_place(c);
    lemma_no_place(v);
    if !is_zero_value(c) {
        lemma_apart(c);
    }
    if !is_zero_value(v) {
        lemma_apart(v);
    }
}

proof fn lemma_apart(v: Value)
    requires
        is_numeric(v),
        !is_zero_value(v),
    ensures
        as_double(v) > 0 || as_double(v) < -1,
{
    lemma_no_place(v);
    if let Value::Int(n) = v {
        lemma_mixed(n, 0u64);
        lemma_double_of(n);
        if n == -1 {
            assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
            lemma_small(1);
        }
        let m = (if n < 0 {
            -n
        } else {
            n
        }) as nat;
        assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
        assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        if m < two_to(53) {
            lemma_small(m);
            lemma_two_to_above(1074);
            assert(m * two_to(1074) > 0) by (nonlinear_arith)
                requires
                    m > 0,
                    two_to(1074) > 0,
            ;
            assert(size_of(0) == 0);
        } else {
            lemma_large(m);
        }
    }
}

/// What a script computes stands beside a literal as the module asks it.
pub(super) proof fn lemma_meets_asked(
    q: Asked,
    x: Value,
    minus: bool,
    zeros: Option<bool>,
    sign: Sign,
    v: Value,
)
    requires
        is_followed(sign, v),
        carries(zeros, minus, v),
    ensures
        ({
            let is = |op: Op| compared(q.env, q.own, op, x, one_zero(v));
            meets(q, with_zero(x, minus), sign, v) == asks_so(is, zeros, sign, v)
        }),
{
    let all = listed(one(x));
    let made = listed(one(with_zero(x, minus)));
    let b = one_zero(v);
    lemma_settled(x);
    assert(made.len() == all.len());
    assert forall|i: int| 0 <= i < all.len() implies one(#[trigger] made[i]) == signed_zero(
        one(all[i]),
        minus,
    ) by {
        lemma_settled(all[i]);
    }
    let one_is = |i: int, op: Op| there(one(all[i])) && by_op(op, key(one(all[i])), key(b));
    assert forall|i: int| 0 <= i < all.len() implies one_stands(q, one(#[trigger] made[i]), sign, v)
        == asks_so(|op: Op| one_is(i, op), zeros, sign, v) by {
        lemma_settled(all[i]);
        lemma_one_stands(q, one(all[i]), minus, zeros, sign, v);
    }
    lemma_compared(q, Op::Eq, x, b);
    lemma_compared(q, Op::Lt, x, b);
    lemma_compared(q, Op::Le, x, b);
    lemma_compared(q, Op::Gt, x, b);
    lemma_compared(q, Op::Ge, x, b);
    let is = |op: Op| compared(q.env, q.own, op, x, b);
    let says = |i: int| one_stands(q, one(made[i]), sign, v);
    let whole = asks_so(is, zeros, sign, v);
    if meets(q, with_zero(x, minus), sign, v) {
        let i = choose|i: int|
            0 <= i < made.len() && one_stands(q, one(#[trigger] made[i]), sign, v);
        assert(all[i] == all[i]);
        assert(whole);
    }
    if whole {
        let op = if !is_order(sign) {
            Op::Eq
        } else {
            let below = sign is Lt || sign is Le;
            let strict = if below {
                Op::Lt
            } else {
                Op::Gt
            };
            if !is_parted(sign, v == Value::Real(SIGN)) {
                op_of(order_of(sign))
            } else if zeros is None {
                if below {
                    Op::Lt
                } else {
                    Op::Ge
                }
            } else if is(strict) {
                strict
            } else {
                Op::Eq
            }
        };
        assert(is(op));
        let i = choose|i: int|
            0 <= i < all.len() && {
                let a = one(#[trigger] all[i]);
                there(a) && by_op(op, key(a), key(b))
            };
        assert(one_is(i, op));
        assert(one_stands(q, one(made[i]), sign, v));
    }
}

} // verus!
