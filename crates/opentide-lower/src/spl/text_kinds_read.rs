//! How the texts of `sort` stand and what number each starts with, for
//! [`text_kinds`](super::text_kinds).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    blanks, hex_digit, hex_length, hex_value, is_blank, is_hex, number_length, number_start,
    sort_number, whole,
};
#[cfg(verus_keep_ghost)]
use super::text_kinds::*;
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, is_exponent, is_number, leading, read_number, starts, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, key, texts, turned, two_to};
use vstd::prelude::*;

verus! {

// ---- How texts stand
pub(in crate::spl) proof fn lemma_texts_flip(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
        texts(a, b) is Tied <==> a == b,
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        if a.len() == 0 && b.len() == 0 {
            assert(a =~= b);
        }
    } else {
        lemma_texts_flip(a.skip(1), b.skip(1));
        if a[0] == b[0] && a.skip(1) == b.skip(1) {
            assert(a =~= seq![a[0]] + a.skip(1));
            assert(b =~= seq![b[0]] + b.skip(1));
        }
        assert((a[0] as int == b[0] as int) <==> a[0] == b[0]);
    }
}

/// What stands before a third stands before all that do not.
pub(in crate::spl) proof fn lemma_texts_below(a: Text, b: Text, c: Text)
    requires
        texts(a, c) is Before,
        !(texts(b, c) is Before),
    ensures
        texts(a, b) is Before,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && a[0] == c[0] {
        lemma_texts_below(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// The first characters decide where they differ.
pub(in crate::spl) proof fn lemma_texts_first(a: Text, b: Text)
    requires
        a.len() > 0,
        b.len() > 0,
        a[0] < b[0],
    ensures
        texts(a, b) is Before,
        texts(b, a) is After,
{
}

/// The second characters decide where the first are the same.
pub(in crate::spl) proof fn lemma_texts_second(a: Text, b: Text)
    requires
        a.len() > 1,
        b.len() > 1,
        a[0] == b[0],
        a[1] < b[1],
    ensures
        texts(a, b) is Before,
{
    assert(a.skip(1)[0] == a[1] && b.skip(1)[0] == b[1]);
    lemma_texts_first(a.skip(1), b.skip(1));
}

/// A text stands before a longer one that starts with it.
pub(in crate::spl) proof fn lemma_texts_prefix(a: Text, b: Text)
    requires
        a.len() < b.len(),
        b.take(a.len() as int) == a,
    ensures
        texts(a, b) is Before,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(b.take(a.len() as int)[0] == a[0]);
        assert(b.skip(1).take(a.skip(1).len() as int) =~= a.skip(1)) by {
            assert forall|i: int| 0 <= i < a.skip(1).len() implies b.skip(1).take(
                a.skip(1).len() as int,
            )[i] == #[trigger] a.skip(1)[i] by {
                assert(b.take(a.len() as int)[i + 1] == a[i + 1]);
            }
        }
        lemma_texts_prefix(a.skip(1), b.skip(1));
    }
}

pub(in crate::spl) proof fn lemma_below_zero(t: Text)
    requires
        t.len() > 0,
        t[0] != '0',
    ensures
        texts(t, "0"@) is Before <==> t[0] < '0',
{
    reveal_strlit("0");
    assert((t[0] as int) != ('0' as int));
}

pub(in crate::spl) proof fn lemma_below_minus(t: Text)
    ensures
        texts(t, "-:"@) is Before <==> t.len() == 0 || t[0] < '-' || (t[0] == '-' && (t.len() == 1
            || t[1] < ':')),
{
    reveal_strlit("-:");
    let m = "-:"@;
    if t.len() > 0 && t[0] == '-' {
        let u = t.skip(1);
        let v = m.skip(1);
        assert(texts(t, m) == texts(u, v));
        assert(v.len() == 1 && v[0] == ':');
        if u.len() > 0 {
            assert(u[0] == t[1]);
            if u[0] == ':' {
                assert(v.skip(1).len() == 0);
                assert(texts(u, v) == texts(u.skip(1), v.skip(1)));
            }
        }
    }
}

// ---- What a text starts with
pub(in crate::spl) proof fn lemma_zeros(t: Text)
    ensures
        zeros(t) <= t.len(),
        forall|i: int| 0 <= i < zeros(t) ==> #[trigger] t[i] == '0',
        zeros(t) < t.len() ==> t[zeros(t) as int] != '0',
    decreases t.len(),
{
    if t.len() > 0 && t[0] == '0' {
        lemma_zeros(t.skip(1));
        assert forall|i: int| 0 <= i < zeros(t) implies #[trigger] t[i] == '0' by {
            if i > 0 {
                assert(t.skip(1)[i - 1] == '0');
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_leading(t: Text)
    ensures
        leading(t) <= t.len(),
        forall|i: int| 0 <= i < leading(t) ==> '0' <= #[trigger] t[i] <= '9',
        leading(t) < t.len() ==> !('0' <= t[leading(t) as int] <= '9'),
    decreases t.len(),
{
    if t.len() > 0 && '0' <= t[0] <= '9' {
        lemma_leading(t.skip(1));
        assert forall|i: int| 0 <= i < leading(t) implies '0' <= #[trigger] t[i] <= '9' by {
            if i > 0 {
                assert('0' <= t.skip(1)[i - 1] <= '9');
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_leading_is(t: Text, n: nat)
    requires
        n <= t.len(),
        forall|i: int| 0 <= i < n ==> '0' <= #[trigger] t[i] <= '9',
        n < t.len() ==> !('0' <= t[n as int] <= '9'),
    ensures
        leading(t) == n,
{
    lemma_leading(t);
    if leading(t) < n {
        assert('0' <= t[leading(t) as int] <= '9');
    } else if leading(t) > n {
        assert('0' <= t[n as int] <= '9');
    }
}

pub(in crate::spl) proof fn lemma_leading_take(t: Text, k: nat)
    requires
        k <= t.len(),
    ensures
        leading(t.take(k as int)) == if leading(t) < k {
            leading(t)
        } else {
            k
        },
{
    lemma_leading(t);
    let n = if leading(t) < k {
        leading(t)
    } else {
        k
    };
    lemma_leading_is(t.take(k as int), n);
}

/// What `is_number` asks of a text behind its sign.
pub(in crate::spl) open spec fn number_body(body: Text) -> bool {
    let whole = leading(body);
    let rest = body.skip(whole as int);
    if rest.len() > 0 && rest[0] == '.' {
        let after = rest.skip(1);
        whole + leading(after) > 0 && is_exponent(after.skip(leading(after) as int))
    } else {
        whole > 0 && is_exponent(rest)
    }
}

/// A power that a start of a text is, the text starts with.
pub(in crate::spl) proof fn lemma_power(v: Text, j: nat)
    requires
        0 < j <= v.len(),
        is_exponent(v.take(j as int)),
    ensures
        j <= power_length(v),
{
    let x = v.take(j as int);
    let d = unsigned(x.skip(1));
    assert(x[0] == v[0]);
    assert(x.skip(1) =~= v.skip(1).take(j - 1));
    let w = v.skip(1);
    let u = unsigned(w);
    assert(d.len() <= u.len() && d =~= u.take(d.len() as int)) by {
        assert(x.skip(1).len() > 0);
        assert(x.skip(1)[0] == w[0]);
    }
    lemma_leading_take(u, d.len());
}

/// A number that a start of a text is, is no longer than the one the text starts with.
pub(in crate::spl) proof fn lemma_prefix_number(u: Text, k: nat)
    requires
        k <= u.len(),
        number_body(u.take(k as int)),
    ensures
        0 < k <= decimal_length(u),
{
    let p = u.take(k as int);
    lemma_leading(u);
    lemma_leading_take(u, k);
    let w = leading(p);
    let rest = p.skip(w as int);
    let more = u.skip(leading(u) as int);
    if rest.len() > 0 && rest[0] == '.' {
        assert(w < k && w == leading(u));
        assert(more[0] == '.');
        let after = rest.skip(1);
        let all = more.skip(1);
        assert(after =~= all.take(k - w - 1));
        lemma_leading(all);
        lemma_leading_take(all, (k - w - 1) as nat);
        let a = leading(after);
        let m = w + 1 + leading(all);
        assert(w + leading(all) > 0);
        if k > m {
            assert(a == leading(all));
            let v = u.skip(m as int);
            assert(after.skip(a as int) =~= v.take(k - m));
            lemma_power(v, (k - m) as nat);
        }
    } else {
        assert(w > 0);
        if k > w {
            assert(w == leading(u));
            let v = u.skip(w as int);
            assert(rest =~= v.take(k - w));
            assert(rest[0] == 'e' || rest[0] == 'E');
            assert(more[0] == rest[0]);
            lemma_power(v, (k - w) as nat);
        }
    }
}

pub(in crate::spl) proof fn lemma_decimal_bound(u: Text)
    ensures
        decimal_length(u) <= u.len(),
        decimal_length(u) > 0 ==> u.len() > 0 && ('0' <= u[0] <= '9' || u[0] == '.'),
{
    lemma_leading(u);
    let w = leading(u);
    let more = u.skip(w as int);
    let mantissa = if more.len() > 0 && more[0] == '.' && w + leading(more.skip(1)) > 0 {
        w + 1 + leading(more.skip(1))
    } else {
        w
    };
    if more.len() > 0 {
        lemma_leading(more.skip(1));
    }
    let v = u.skip(mantissa as int);
    if v.len() > 0 && leading(unsigned(v.skip(1))) > 0 {
        lemma_leading(unsigned(v.skip(1)));
    }
    assert(power_length(v) <= v.len());
    if decimal_length(u) > 0 {
        assert(mantissa > 0);
        if w > 0 {
            assert('0' <= u[0] <= '9');
        } else {
            assert(more =~= u);
        }
    }
}

pub(in crate::spl) proof fn lemma_number_length(r: Text, n: nat, d: nat)
    requires
        d <= n <= r.len(),
        d > 0 ==> read_number(r.take(d as int)) is Some,
        forall|k: int| d < k <= n ==> read_number(#[trigger] r.take(k)) is None,
    ensures
        number_length(r, n) == d,
    decreases n,
{
    if n > d {
        assert(read_number(r.take(n as int)) is None);
        lemma_number_length(r, (n - 1) as nat, d);
    }
}

/// `sort`'s number is the longest decimal one that a text starts with.
pub(in crate::spl) proof fn lemma_start(t: Text)
    requires
        in_double(t),
        !is_hex(unsigned(rest(t))),
    ensures
        number_start(t) == decimal_start(t),
        decimal_start(t) matches Some(x) ==> (x.len() == rest(t).len() <==> is_number(rest(t))),
        is_number(rest(t)) ==> decimal_start(t) is Some,
{
    let r = rest(t);
    let body = unsigned(r);
    let s = r.len() - body.len();
    let d = decimal_length(body);
    lemma_decimal_bound(body);
    let end: nat = if d == 0 {
        0
    } else {
        (s + d) as nat
    };
    assert forall|k: int| 0 < k <= r.len() && is_number(#[trigger] r.take(k)) implies k <= end by {
        let x = r.take(k);
        assert(x[0] == r[0]);
        assert(unsigned(x) =~= body.take(k - s));
        lemma_prefix_number(body, (k - s) as nat);
    }
    assert forall|k: int| end < k <= r.len() implies read_number(#[trigger] r.take(k)) is None by {
        if is_number(r.take(k)) {
            assert(k <= end);
        }
    }
    lemma_number_length(r, r.len(), end);
    assert(r.take(r.len() as int) =~= r);
    if is_number(r) {
        assert(r.len() > 0) by {
            if r.len() == 0 {
                assert(body.len() == 0);
                assert(body.skip(0).len() == 0);
            }
        }
        assert(r.len() <= end);
    }
}

// ---- What a hexadecimal number counts
pub(in crate::spl) proof fn lemma_hex_length(v: Text)
    ensures
        hex_length(v) <= v.len(),
        forall|i: int| 0 <= i < hex_length(v) ==> hex_digit(#[trigger] v[i]) is Some,
        hex_length(v) < v.len() ==> hex_digit(v[hex_length(v) as int]) is None,
    decreases v.len(),
{
    if v.len() > 0 && hex_digit(v[0]) is Some {
        lemma_hex_length(v.skip(1));
        assert forall|i: int| 0 <= i < hex_length(v) implies hex_digit(#[trigger] v[i]) is Some by {
            if i > 0 {
                assert(hex_digit(v.skip(1)[i - 1]) is Some);
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_hex_zero(w: Text)
    requires
        forall|i: int| 0 <= i < w.len() ==> hex_digit(#[trigger] w[i]) is Some,
    ensures
        hex_value(w) == 0 <==> forall|i: int| 0 <= i < w.len() ==> #[trigger] w[i] == '0',
    decreases w.len(),
{
    if w.len() > 0 {
        let p = w.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies hex_digit(#[trigger] p[i]) is Some by {
            assert(p[i] == w[i]);
        }
        lemma_hex_zero(p);
        let c = w.last();
        assert(hex_digit(w[w.len() - 1]) is Some);
        assert(hex_digit(c) == Some(0nat) <==> c == '0');
        if hex_value(w) == 0 {
            assert forall|i: int| 0 <= i < w.len() implies #[trigger] w[i] == '0' by {
                if i < p.len() {
                    assert(p[i] == '0');
                }
            }
        }
        if forall|i: int| 0 <= i < w.len() ==> #[trigger] w[i] == '0' {
            assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == '0' by {
                assert(w[i] == '0');
            }
            assert(w[w.len() - 1] == '0');
        }
    }
}

pub(in crate::spl) proof fn lemma_hex_counts(t: Text)
    requires
        is_hex(t),
    ensures
        hex_value(t.skip(2).take(hex_length(t.skip(2)) as int)) > 0 <==> nonzero_hex(t),
        !nonzero(t),
{
    let v = t.skip(2);
    let n = hex_length(v);
    let z = zeros(v);
    lemma_hex_length(v);
    lemma_zeros(v);
    let w = v.take(n as int);
    assert forall|i: int| 0 <= i < w.len() implies hex_digit(#[trigger] w[i]) is Some by {
        assert(w[i] == v[i]);
    }
    lemma_hex_zero(w);
    if z > n {
        assert(v[n as int] == '0');
    }
    if n <= z {
        assert forall|i: int| 0 <= i < w.len() implies #[trigger] w[i] == '0' by {
            assert(v[i] == '0');
        }
    } else {
        assert(w[z as int] == v[z as int]);
    }
    let past = past_zeros(v);
    if z < v.len() {
        assert(past[0] == v[z as int]);
    }
    assert(nonzero_hex(t) <==> z < n);
    // No decimal digit of it counts.
    lemma_zeros(t);
    assert(zeros(t) == 1) by {
        if zeros(t) == 0 {
            assert(t[0] != '0');
        } else if zeros(t) > 1 {
            assert(t[1] == '0');
        }
    }
    assert(past_zeros(t)[0] == t[1]);
}

// ---- The number of a text
/// The number that `sort` reads of a text, as its key has it.
pub(in crate::spl) open spec fn amount(t: Text) -> int {
    match sort_number(t) {
        Some((x, _)) => key(x)->Number_0,
        None => 0,
    }
}

pub(in crate::spl) proof fn lemma_unit()
    ensures
        two_to(1074) == 2 * two_to(1073),
        two_to(1073) > 0,
{
    lemma_two_to(1073);
}

pub(in crate::spl) proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

pub(in crate::spl) proof fn lemma_signs(size: int, unit: int)
    requires
        size >= 0,
        unit > 0,
    ensures
        size * unit >= 0,
        size * unit == 0 <==> size == 0,
        (-size) * unit == -(size * unit),
{
    assert(size * unit >= 0 && (size * unit == 0 <==> size == 0) && (-size) * unit == -(size
        * unit)) by (nonlinear_arith)
        requires
            size >= 0,
            unit > 0,
    ;
}

#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_number(t: Text)
    requires
        in_double(t),
    ensures
        sort_number(t) is Some <==> decimal_start(t) is Some,
        alone(t) ==> decimal_start(t) is Some,
        sort_number(t) matches Some(x) ==> {
            &&& key(x.0) == Key::Number(amount(t))
            &&& x.1 == alone(t)
            &&& amount(t) < 0 <==> negative(t)
            &&& amount(t) == 0 <==> !(nonzero(unsigned(rest(t))) || nonzero_hex(unsigned(rest(t))))
            &&& rest(t).len() > 0 && rest(t)[0] == '-' ==> amount(t) <= 0
        },
{
    let r = rest(t);
    let body = unsigned(r);
    lemma_unit();
    if r.len() > 0 && r[0] == '-' {
        assert(body == r.skip(1));
    }
    if is_hex(body) {
        let v = body.skip(2);
        let size = hex_value(v.take(hex_length(v) as int)) as int;
        lemma_hex_counts(body);
        lemma_signs(size, two_to(1074) as int);
        // It starts with the digit 0.
        assert(leading(body) > 0) by {
            assert(body[0] == '0');
        }
        assert(decimal_length(body) > 0) by {
            let more = body.skip(leading(body) as int);
            lemma_leading_is(body, 1);
        }
        // It is a number where it ends.
        lemma_leading_is(body, 1);
        assert(body.skip(1)[0] == body[1]);
        assert(!is_number(r));
        assert(amount(t) == if r[0] == '-' {
            -(size * two_to(1074))
        } else {
            size * two_to(1074)
        });
        if r.len() > 0 && r[0] != '-' {
            assert(!negative(t));
        }
    } else {
        lemma_start(t);
        assert(!nonzero_hex(body)) by {
            if nonzero_hex(body) {
                let v = body.skip(2);
                lemma_zeros(v);
                let z = zeros(v);
                assert(past_zeros(v)[0] == v[z as int]);
                if z == 0 {
                    assert(hex_length(v) > 0);
                } else {
                    assert(v[0] == '0');
                    assert(hex_length(v) > 0);
                }
            }
        }
    }
}

// ---- Plain numbers
/// A text with a number starts with a blank, a sign, a point or a digit.
pub(in crate::spl) proof fn lemma_starts_number(t: Text)
    requires
        decimal_start(t) is Some,
    ensures
        t.len() > 0,
        is_blank(t[0]) || t[0] == '+' || t[0] == '-' || t[0] == '.' || '0' <= t[0] <= '9',
        !is_blank(t[0]) ==> rest(t) == t,
{
    if t.len() == 0 {
        assert(rest(t) =~= t);
        assert(unsigned(t) == t);
        lemma_decimal_bound(t);
    } else if !is_blank(t[0]) {
        assert(blanks(t) == 0);
        assert(t.skip(0) =~= t);
        lemma_decimal_bound(unsigned(t));
    }
}

pub(in crate::spl) proof fn lemma_digits_positive(p: Text)
    requires
        all_digits(p),
        p[0] != '0',
    ensures
        digits_value(p) > 0,
    decreases p.len(),
{
    lemma_leading(p);
    assert('0' <= p[0] <= '9');
    if p.len() > 1 {
        let q = p.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies '0' <= #[trigger] q[i] <= '9' by {
            assert(q[i] == p[i]);
        }
        lemma_leading_is(q, q.len());
        lemma_digits_positive(q);
    } else {
        assert(p.drop_last().len() == 0);
        assert(p.last() == p[0]);
        assert((p[0] as nat) != ('0' as nat));
        assert(digits_value(p.drop_last()) == 0);
    }
}

/// A whole number is written one way without zeros before it.
pub(in crate::spl) proof fn lemma_digits_one(p: Text, q: Text)
    requires
        all_digits(p),
        all_digits(q),
        p.len() == 1 || p[0] != '0',
        q.len() == 1 || q[0] != '0',
        digits_value(p) == digits_value(q),
    ensures
        p == q,
    decreases p.len(),
{
    lemma_leading(p);
    lemma_leading(q);
    let pp = p.drop_last();
    let qq = q.drop_last();
    assert('0' <= p[p.len() - 1] <= '9');
    assert('0' <= q[q.len() - 1] <= '9');
    assert(digits_value(p) == 10 * digits_value(pp) + (p.last() as nat - 48) as nat);
    assert(digits_value(q) == 10 * digits_value(qq) + (q.last() as nat - 48) as nat);
    assert(p.last() == q.last());
    assert forall|i: int| 0 <= i < pp.len() implies '0' <= #[trigger] pp[i] <= '9' by {
        assert(pp[i] == p[i]);
    }
    assert forall|i: int| 0 <= i < qq.len() implies '0' <= #[trigger] qq[i] <= '9' by {
        assert(qq[i] == q[i]);
    }
    if pp.len() > 0 {
        lemma_leading_is(pp, pp.len());
        assert(pp[0] == p[0]);
        lemma_digits_positive(pp);
    }
    if qq.len() > 0 {
        lemma_leading_is(qq, qq.len());
        assert(qq[0] == q[0]);
        lemma_digits_positive(qq);
    }
    if pp.len() > 0 {
        assert(qq.len() > 0);
        lemma_digits_one(pp, qq);
    } else {
        assert(qq.len() == 0);
        assert(pp =~= qq);
    }
    assert(p =~= pp.push(p.last()));
    assert(q =~= qq.push(q.last()));
}

/// A plain number that a double does not round is told by its value.
pub(in crate::spl) proof fn lemma_plain_told(a: Text, b: Text)
    requires
        in_double(a),
        in_double(b),
        plain(a),
        plain(b),
        !long(a),
        !long(b),
        decimal_start(a) is Some,
        decimal_start(b) is Some,
        amount(a) == amount(b),
    ensures
        a == b,
{
    lemma_plain_amount(a);
    lemma_plain_amount(b);
    lemma_unit();
    let unit = two_to(1074) as int;
    let m = signed_value(a);
    let n = signed_value(b);
    assert(m == n) by (nonlinear_arith)
        requires
            m * unit == n * unit,
            unit > 0,
    ;
    let p = magnitude(a);
    let q = magnitude(b);
    assert(all_digits(p) && (p.len() == 1 || p[0] != '0') && (a[0] == '-' ==> digits_value(p) > 0))
        by {
        lemma_magnitude(a);
    }
    assert(all_digits(q) && (q.len() == 1 || q[0] != '0') && (b[0] == '-' ==> digits_value(q) > 0))
        by {
        lemma_magnitude(b);
    }
    assert((a[0] == '-') == (b[0] == '-'));
    lemma_digits_one(p, q);
    if a[0] == '-' {
        assert(a =~= seq!['-'] + p);
        assert(b =~= seq!['-'] + q);
    }
}

/// The digits of a plain number.
pub(in crate::spl) open spec fn magnitude(t: Text) -> Text {
    if t.len() > 0 && t[0] == '-' {
        t.skip(1)
    } else {
        t
    }
}

pub(in crate::spl) open spec fn signed_value(t: Text) -> int {
    if t.len() > 0 && t[0] == '-' {
        -(digits_value(magnitude(t)) as int)
    } else {
        digits_value(magnitude(t)) as int
    }
}

pub(in crate::spl) proof fn lemma_magnitude(t: Text)
    requires
        plain(t),
        decimal_start(t) is Some,
    ensures
        t.len() > 0,
        all_digits(magnitude(t)),
        magnitude(t).len() == 1 || magnitude(t)[0] != '0',
        t[0] == '-' ==> digits_value(magnitude(t)) > 0,
{
    lemma_starts_number(t);
    if t == seq!['0'] {
        lemma_leading_is(t, 1);
    } else {
        if t[0] != '-' {
            assert(counts(t));
        }
        let p = magnitude(t);
        assert(counts(p));
        if t[0] == '-' {
            lemma_digits_positive(p);
        }
    }
}

pub(in crate::spl) proof fn lemma_plain_amount(t: Text)
    requires
        in_double(t),
        plain(t),
        !long(t),
        decimal_start(t) is Some,
    ensures
        amount(t) == signed_value(t) * two_to(1074),
{
    lemma_magnitude(t);
    lemma_starts_number(t);
    let p = magnitude(t);
    lemma_leading(p);
    assert('0' <= p[0] <= '9');
    assert(!is_blank(t[0]));
    assert(rest(t) == t);
    assert(unsigned(t) == p);
    assert(!is_hex(p)) by {
        if p.len() > 2 {
            assert('0' <= p[1] <= '9');
        }
    }
    assert(p.skip(p.len() as int).len() == 0);
    assert(is_number(t));
    lemma_start(t);
    assert(decimal_start(t)->0 =~= t);
    assert(sort_number(t)->0 == (read_number(t)->0, true));
    assert(read_number(t) matches Some(v) && v is Int);
}

/// What a whole number in plain digits counts.
pub(in crate::spl) proof fn lemma_whole_amount(b: Text)
    requires
        in_double(b),
        all_digits(b),
    ensures
        digits_value(b) <= 0x7fff_ffff_ffff_ffff ==> amount(b) == digits_value(b) * two_to(1074),
        digits_value(b) > 0x7fff_ffff_ffff_ffff ==> amount(b) >= 0x10_0000_0000_0000 * two_to(1074),
{
    lemma_leading(b);
    assert('0' <= b[0] <= '9');
    assert(blanks(b) == 0);
    assert(b.skip(0) =~= b);
    assert(unsigned(b) == b);
    assert(!is_hex(b)) by {
        if b.len() > 2 {
            assert('0' <= b[1] <= '9');
        }
    }
    assert(b.skip(b.len() as int).len() == 0);
    assert(is_number(b));
    lemma_start(b);
    assert(decimal_start(b)->0 =~= b);
    assert((sort_number(b)->0).0 == read_number(b)->0);
    if digits_value(b) <= 0x7fff_ffff_ffff_ffff {
        assert(read_number(b) == Some(
            opentide_semantics::value::Value::Int(digits_value(b) as int),
        ));
    }
}

} // verus!
