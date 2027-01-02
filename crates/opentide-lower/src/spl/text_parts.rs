//! What the parts of `sort`'s patterns find: numbers, what stands before them and zeros.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{hex_digit, hex_length, is_hex, whole};
#[cfg(verus_keep_ghost)]
use super::patterned::{
    Item, Pat, Sign, ascii_digit, fits, has, is_one, items_have, leads, run_to,
};
#[cfg(verus_keep_ghost)]
use super::text_rows::{
    lemma_digit_run, lemma_either_leads, lemma_end_leads, lemma_few_has, lemma_grouped_fits,
    lemma_hex_has, lemma_hex_run, lemma_many_fits, lemma_maybe_fits, lemma_maybe_one_fits,
    lemma_maybe_one_leads, lemma_once_fits, lemma_once_leads, lemma_one_item_leads,
    lemma_one_leads, lemma_one_then_fits, lemma_run, lemma_some_end_leads, lemma_whole_run,
    lemma_wrapped, lemma_zero_run,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{is_exponent, leading, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

// ---- The shared parts
pub(in crate::spl) proof fn lemma_grouped_maybe(a: Pat, b: Pat, t: Text, i: nat)
    requires
        is_one(a),
    ensures
        leads(then(held(then(a, Sign::Maybe, Pat::Nothing)), Sign::Once, b), t, i) <==> leads(
            b,
            t,
            i,
        ) || (i < t.len() && has(a, t[i as int]) && leads(b, t, i + 1)),
{
    let h = held(then(a, Sign::Maybe, Pat::Nothing));
    assert forall|m: nat| #[trigger]
        fits(h, t, i, m) <==> m == i || (i < t.len() && m == i + 1 && has(a, t[i as int])) by {
        lemma_grouped_fits(then(a, Sign::Maybe, Pat::Nothing), t, i, m);
        lemma_maybe_one_fits(a, Pat::Nothing, t, i, m);
        assert(fits(Pat::Nothing, t, i, m) <==> m == i);
        if i < t.len() {
            assert(fits(Pat::Nothing, t, i + 1, m) <==> m == i + 1);
        }
    }
    lemma_once_leads(h, b, t, i);
    assert(leads(b, t, i) ==> fits(h, t, i, i));
    assert(i < t.len() && has(a, t[i as int]) && leads(b, t, i + 1) ==> fits(h, t, i, i + 1));
}

/// `0[xX]` and a row.
pub(in crate::spl) proof fn lemma_prefix_leads(b: Pat, t: Text, i: nat)
    ensures
        leads(then(Pat::One('0'), Sign::Once, then(ex(), Sign::Once, b)), t, i) <==> i + 1 < t.len()
            && t[i as int] == '0' && (t[i + 1int] == 'x' || t[i + 1int] == 'X') && leads(
            b,
            t,
            i + 2,
        ),
{
    lemma_one_leads(Pat::One('0'), then(ex(), Sign::Once, b), t, i);
    lemma_one_leads(ex(), b, t, i + 1);
    if i + 1 < t.len() {
        lemma_few_has(t[i + 1int]);
    }
}

pub(in crate::spl) proof fn lemma_hex_body(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        leads(
            then(
                Pat::One('0'),
                Sign::Once,
                then(ex(), Sign::Once, just(held(then(hex_digits(), Sign::Some, Pat::Nothing)))),
            ),
            t,
            i,
        ) <==> is_hex(t.skip(i as int)),
{
    let digits = then(hex_digits(), Sign::Some, Pat::Nothing);
    lemma_prefix_leads(just(held(digits)), t, i);
    if i + 2 <= t.len() {
        lemma_wrapped(held(digits), t, i + 2);
        lemma_wrapped(digits, t, i + 2);
        lemma_some_end_leads(hex_digits(), t, i + 2);
        assert(t.skip(i as int).skip(2) =~= t.skip((i + 2) as int));
        if i + 2 < t.len() {
            lemma_hex_has(t[i + 2int]);
            assert(hex_length(t.skip((i + 2) as int)) > 0 <==> hex_digit(t[i + 2int]) is Some);
        }
    }
}

/// `[xX]0*[1-9a-fA-F]`.
pub(in crate::spl) proof fn lemma_nonzero_hex_leads(t: Text, i: nat)
    ensures
        leads(nonzero_hex_pat(), t, i) <==> i < t.len() && (t[i as int] == 'x' || t[i as int]
            == 'X') && {
            let v = past_zeros(t.skip((i + 1) as int));
            v.len() > 0 && hex_digit(v[0]) is Some && v[0] != '0'
        },
{
    let last = just(hex_counts());
    let tail = then(Pat::One('0'), Sign::Many, last);
    lemma_one_leads(ex(), tail, t, i);
    if i < t.len() {
        lemma_few_has(t[i as int]);
        assert forall|m: nat|
            m < t.len() && has(Pat::One('0'), t[m as int]) implies !#[trigger] leads(
            last,
            t,
            m,
        ) by {
            lemma_one_item_leads(hex_counts(), t, m);
            lemma_hex_has(t[m as int]);
        }
        lemma_whole_run(Pat::One('0'), Sign::Many, last, t, i + 1);
        lemma_zero_run(t, i + 1);
        lemma_run(Pat::One('0'), t, i + 1);
        let e = run_to(Pat::One('0'), t, i + 1);
        lemma_one_item_leads(hex_counts(), t, e);
        let v = past_zeros(t.skip((i + 1) as int));
        assert(v =~= t.skip(e as int));
        if e < t.len() {
            lemma_hex_has(t[e as int]);
        }
    }
}

pub(in crate::spl) proof fn lemma_zeros_most(t: Text)
    ensures
        zeros(t) <= t.len(),
        past_zeros(t).len() > 0 ==> past_zeros(t)[0] != '0',
    decreases t.len(),
{
    if t.len() > 0 && t[0] == '0' {
        lemma_zeros_most(t.skip(1));
        assert(past_zeros(t) =~= past_zeros(t.skip(1)));
    } else {
        assert(past_zeros(t) =~= t);
    }
}

/// `0*(?:\.0*)?[1-9]`.
pub(in crate::spl) proof fn lemma_nonzero_leads(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        leads(nonzero_pat(), t, i) <==> nonzero(t.skip(i as int)),
{
    let zero = Pat::One('0');
    let point = then(Pat::Escaped('.'), Sign::Once, then(zero, Sign::Many, Pat::Nothing));
    let last = just(one_to_nine());
    let tail = then(group(point), Sign::Maybe, last);
    assert forall|m: nat, j: nat| #[trigger]
        fits(group(point), t, m, j) <==> m < t.len() && t[m as int] == '.' && m + 1 <= j <= run_to(
            zero,
            t,
            m + 1,
        ) by {
        lemma_grouped_fits(point, t, m, j);
        lemma_one_then_fits(Pat::Escaped('.'), then(zero, Sign::Many, Pat::Nothing), t, m, j);
        if m < t.len() {
            lemma_many_fits(zero, Sign::Many, Pat::Nothing, t, m + 1, j);
            lemma_run(zero, t, m + 1);
            assert(fits(Pat::Nothing, t, j, j));
        }
    }
    assert forall|m: nat| #[trigger]
        leads(tail, t, m) <==> leads(last, t, m) || exists|j: nat| #[trigger]
            fits(group(point), t, m, j) && leads(last, t, j) by {
        if leads(tail, t, m) {
            let k = choose|k: nat| #[trigger] fits(tail, t, m, k);
            lemma_maybe_fits(group(point), last, t, m, k);
            if !fits(last, t, m, k) {
                let j = choose|j: nat| #[trigger]
                    fits(group(point), t, m, j) && fits(last, t, j, k);
                assert(leads(last, t, j));
            }
        }
        if leads(last, t, m) {
            let k = choose|k: nat| #[trigger] fits(last, t, m, k);
            lemma_maybe_fits(group(point), last, t, m, k);
        }
        if exists|j: nat| #[trigger] fits(group(point), t, m, j) && leads(last, t, j) {
            let j = choose|j: nat| #[trigger] fits(group(point), t, m, j) && leads(last, t, j);
            let k = choose|k: nat| #[trigger] fits(last, t, j, k);
            lemma_maybe_fits(group(point), last, t, m, k);
        }
    }
    assert forall|m: nat| m < t.len() && has(zero, t[m as int]) implies !#[trigger] leads(
        tail,
        t,
        m,
    ) by {
        lemma_one_item_leads(one_to_nine(), t, m);
        lemma_few_has(t[m as int]);
    }
    lemma_whole_run(zero, Sign::Many, tail, t, i);
    lemma_zero_run(t, i);
    lemma_run(zero, t, i);
    let e = run_to(zero, t, i);
    let u = t.skip(i as int);
    let v = past_zeros(u);
    assert(v =~= t.skip(e as int));
    lemma_one_item_leads(one_to_nine(), t, e);
    if e < t.len() {
        lemma_few_has(t[e as int]);
    }
    assert(leads(last, t, e) <==> counts(v));
    if e < t.len() && t[e as int] == '.' {
        lemma_zero_run(t, e + 1);
        lemma_run(zero, t, e + 1);
        let z = run_to(zero, t, e + 1);
        assert(v.skip(1) =~= t.skip((e + 1) as int));
        assert(past_zeros(v.skip(1)) =~= t.skip(z as int));
        lemma_one_item_leads(one_to_nine(), t, z);
        if z < t.len() {
            lemma_few_has(t[z as int]);
        }
        assert(leads(last, t, z) <==> counts(past_zeros(v.skip(1))));
        if leads(last, t, z) {
            assert(fits(group(point), t, e, z));
        }
        if exists|j: nat| #[trigger] fits(group(point), t, e, j) && leads(last, t, j) {
            let j = choose|j: nat| #[trigger] fits(group(point), t, e, j) && leads(last, t, j);
            lemma_one_item_leads(one_to_nine(), t, j);
            lemma_few_has(t[j as int]);
            if j < z {
                assert(has(zero, t[j as int]));
            }
        }
    }
}

/// `0` and then [`nonzero_hex_pat`].
pub(in crate::spl) proof fn lemma_zero_hex_leads(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        leads(then(Pat::One('0'), Sign::Once, nonzero_hex_pat()), t, i) <==> nonzero_hex(
            t.skip(i as int),
        ),
{
    lemma_one_leads(Pat::One('0'), nonzero_hex_pat(), t, i);
    lemma_nonzero_hex_leads(t, i + 1);
    let u = t.skip(i as int);
    if i + 2 <= t.len() {
        assert(u.skip(2) =~= t.skip((i + 2) as int));
        lemma_zeros_most(u.skip(2));
    }
}

// ---- The decimal number
pub(in crate::spl) open spec fn mantissa_pat() -> Pat {
    either(
        then(
            Pat::Digit,
            Sign::Some,
            then(Pat::Escaped('.'), Sign::Maybe, then(Pat::Digit, Sign::Many, Pat::Nothing)),
        ),
        then(Pat::Escaped('.'), Sign::Once, then(Pat::Digit, Sign::Some, Pat::Nothing)),
    )
}

pub(in crate::spl) open spec fn power_pat() -> Pat {
    then(
        class(seq![Item::One('e'), Item::One('E')]),
        Sign::Once,
        then(plus_minus(), Sign::Maybe, then(Pat::Digit, Sign::Some, Pat::Nothing)),
    )
}

/// Whether a decimal number starts at a place.
pub(in crate::spl) open spec fn starts_decimal(t: Text, m: nat) -> bool {
    m < t.len() && (ascii_digit(t[m as int]) || (t[m as int] == '.' && m + 1 < t.len()
        && ascii_digit(t[m + 1int])))
}

/// Where `a+` and then nothing leads.
pub(in crate::spl) proof fn lemma_some_fits(a: Pat, t: Text, i: nat, j: nat)
    requires
        i <= t.len(),
    ensures
        fits(then(a, Sign::Some, Pat::Nothing), t, i, j) <==> i < j <= run_to(a, t, i),
{
    lemma_many_fits(a, Sign::Some, Pat::Nothing, t, i, j);
    assert(fits(Pat::Nothing, t, j, j));
    assert forall|m: nat| #[trigger] fits(Pat::Nothing, t, m, j) implies m == j by {}
}

pub(in crate::spl) proof fn lemma_any_fits(a: Pat, t: Text, i: nat, j: nat)
    requires
        i <= t.len(),
    ensures
        fits(then(a, Sign::Many, Pat::Nothing), t, i, j) <==> i <= j <= run_to(a, t, i),
{
    lemma_many_fits(a, Sign::Many, Pat::Nothing, t, i, j);
    assert(fits(Pat::Nothing, t, j, j));
    assert forall|m: nat| #[trigger] fits(Pat::Nothing, t, m, j) implies m == j by {}
}

pub(in crate::spl) proof fn lemma_mantissa_start(t: Text, m: nat)
    requires
        m <= t.len(),
    ensures
        (exists|k: nat| #[trigger] fits(mantissa_pat(), t, m, k)) <==> starts_decimal(t, m),
{
    let point = Pat::Escaped('.');
    let more = then(Pat::Digit, Sign::Some, Pat::Nothing);
    let rest = then(point, Sign::Maybe, then(Pat::Digit, Sign::Many, Pat::Nothing));
    let a = then(Pat::Digit, Sign::Some, rest);
    let b = then(point, Sign::Once, more);
    lemma_either_leads(a, b, t, m);
    assert(mantissa_pat() == either(a, b));
    assert forall|d: nat| d <= t.len() implies #[trigger] leads(rest, t, d) by {
        lemma_maybe_one_leads(point, then(Pat::Digit, Sign::Many, Pat::Nothing), t, d);
        lemma_any_fits(Pat::Digit, t, d, d);
        lemma_run(Pat::Digit, t, d);
        assert(leads(then(Pat::Digit, Sign::Many, Pat::Nothing), t, d));
    }
    lemma_run(Pat::Digit, t, m);
    assert(leads(a, t, m) <==> m < t.len() && ascii_digit(t[m as int])) by {
        if leads(a, t, m) {
            let k = choose|k: nat| #[trigger] fits(a, t, m, k);
            lemma_many_fits(Pat::Digit, Sign::Some, rest, t, m, k);
        }
        if m < t.len() && ascii_digit(t[m as int]) {
            lemma_run(Pat::Digit, t, m + 1);
            let e = run_to(Pat::Digit, t, m);
            assert(leads(rest, t, e));
            let k = choose|k: nat| #[trigger] fits(rest, t, e, k);
            lemma_many_fits(Pat::Digit, Sign::Some, rest, t, m, k);
        }
    }
    lemma_one_leads(point, more, t, m);
    if m + 1 <= t.len() {
        lemma_some_end_leads(Pat::Digit, t, m + 1);
    }
}

pub(in crate::spl) proof fn lemma_decimal_leads(t: Text, m: nat)
    requires
        m <= t.len(),
    ensures
        leads(decimal_pat(Pat::Nothing), t, m) <==> starts_decimal(t, m),
{
    let g = group(mantissa_pat());
    let tail = then(group(power_pat()), Sign::Maybe, Pat::Nothing);
    assert(decimal_pat(Pat::Nothing) == then(g, Sign::Once, tail));
    lemma_once_leads(g, tail, t, m);
    lemma_mantissa_start(t, m);
    assert forall|k: nat| #[trigger] leads(tail, t, k) by {
        assert(fits(Pat::Nothing, t, k, k));
        lemma_maybe_fits(group(power_pat()), Pat::Nothing, t, k, k);
    }
    assert forall|k: nat| fits(g, t, m, k) == #[trigger] fits(mantissa_pat(), t, m, k) by {
        lemma_grouped_fits(mantissa_pat(), t, m, k);
    }
    if starts_decimal(t, m) {
        let k = choose|k: nat| #[trigger] fits(mantissa_pat(), t, m, k);
        assert(fits(g, t, m, k) && leads(tail, t, k));
    }
    if leads(decimal_pat(Pat::Nothing), t, m) {
        let k = choose|k: nat| #[trigger] fits(g, t, m, k) && leads(tail, t, k);
        assert(fits(mantissa_pat(), t, m, k));
    }
}

/// A decimal number starts a text without a sign exactly where it has some length.
pub(in crate::spl) proof fn lemma_decimal_length(t: Text, m: nat)
    requires
        m <= t.len(),
    ensures
        decimal_length(t.skip(m as int)) > 0 <==> starts_decimal(t, m),
{
    let u = t.skip(m as int);
    if u.len() > 0 && u[0] == '.' {
        assert(leading(u) == 0);
        assert(u.skip(0) =~= u);
        if u.len() > 1 {
            assert(u.skip(1)[0] == t[m + 1int]);
        }
    }
    if u.len() > 0 {
        assert(u[0] == t[m as int]);
        assert(u.skip(0) =~= u);
    }
}

// ---- A number and nothing else
/// Whether a text is a hexadecimal number and nothing else.
pub(in crate::spl) open spec fn hex_whole(u: Text) -> bool {
    is_hex(u) && hex_length(u.skip(2)) + 2 == u.len()
}

/// [`is_number`] of a text without a sign.
pub(in crate::spl) open spec fn bare(u: Text) -> bool {
    let whole = leading(u);
    let more = u.skip(whole as int);
    if more.len() > 0 && more[0] == '.' {
        let after = more.skip(1);
        whole + leading(after) > 0 && is_exponent(after.skip(leading(after) as int))
    } else {
        whole > 0 && is_exponent(more)
    }
}

pub(in crate::spl) proof fn lemma_power_fits(t: Text, k: nat)
    requires
        k <= t.len(),
    ensures
        k == t.len() || fits(power_pat(), t, k, t.len()) <==> is_exponent(t.skip(k as int)),
{
    let n = t.len();
    let e = class(seq![Item::One('e'), Item::One('E')]);
    let digits = then(Pat::Digit, Sign::Some, Pat::Nothing);
    let signed = then(plus_minus(), Sign::Maybe, digits);
    let x = t.skip(k as int);
    lemma_one_then_fits(e, signed, t, k, n);
    if k < n {
        assert(has(e, t[k as int]) == (t[k as int] == 'e' || t[k as int] == 'E')) by {
            reveal_with_fuel(items_have, 3);
        }
        assert(x[0] == t[k as int]);
        let d = k + 1;
        lemma_maybe_one_fits(plus_minus(), digits, t, d, n);
        lemma_some_fits(Pat::Digit, t, d, n);
        lemma_run(Pat::Digit, t, d);
        lemma_digit_run(t, d);
        let y = x.skip(1);
        assert(y =~= t.skip(d as int));
        if d < n {
            lemma_few_has(t[d as int]);
            assert(y[0] == t[d as int]);
            lemma_some_fits(Pat::Digit, t, d + 1, n);
            lemma_run(Pat::Digit, t, d + 1);
            lemma_digit_run(t, d + 1);
            assert(y.skip(1) =~= t.skip((d + 1) as int));
        }
        assert(unsigned(y) == if d < n && (t[d as int] == '+' || t[d as int] == '-') {
            t.skip((d + 1) as int)
        } else {
            y
        });
    }
}

/// Where the digits and the point of a number can end.
pub(in crate::spl) proof fn lemma_mantissa_fits(t: Text, m: nat, k: nat)
    requires
        m <= t.len(),
    ensures
        fits(mantissa_pat(), t, m, k) <==> {
            let d = run_to(Pat::Digit, t, m);
            ||| m < k <= d
            ||| d < t.len() && t[d as int] == '.' && d + 1 <= k <= run_to(Pat::Digit, t, d + 1) && (
            m < d || d + 1 < k)
        },
{
    let point = Pat::Escaped('.');
    let any = then(Pat::Digit, Sign::Many, Pat::Nothing);
    let more = then(Pat::Digit, Sign::Some, Pat::Nothing);
    let rest = then(point, Sign::Maybe, any);
    let a = then(Pat::Digit, Sign::Some, rest);
    let b = then(point, Sign::Once, more);
    let d = run_to(Pat::Digit, t, m);
    lemma_run(Pat::Digit, t, m);
    assert(mantissa_pat() == either(a, b));
    assert(fits(mantissa_pat(), t, m, k) == (fits(a, t, m, k) || fits(b, t, m, k)));
    assert forall|x: nat| x <= t.len() implies (#[trigger] fits(rest, t, x, k) <==> (x <= k
        <= run_to(Pat::Digit, t, x)) || (x < t.len() && t[x as int] == '.' && x + 1 <= k <= run_to(
        Pat::Digit,
        t,
        x + 1,
    ))) by {
        lemma_maybe_one_fits(point, any, t, x, k);
        lemma_any_fits(Pat::Digit, t, x, k);
        if x < t.len() {
            lemma_any_fits(Pat::Digit, t, x + 1, k);
        }
    }
    lemma_many_fits(Pat::Digit, Sign::Some, rest, t, m, k);
    lemma_one_then_fits(point, more, t, m, k);
    if m < t.len() {
        lemma_some_fits(Pat::Digit, t, m + 1, k);
    }
    // a run that stops before `d` has a digit at its end, not a point

    assert forall|x: nat| m <= x < d implies t[x as int] != '.' by {
        assert(has(Pat::Digit, t[x as int]));
    }
    if fits(a, t, m, k) {
        let x = choose|x: nat| #[trigger] fits(rest, t, x, k) && m <= x <= d && m < x;
        if x < d {
            lemma_run_from(Pat::Digit, t, m, x);
        }
    }
    if m < k <= d {
        assert(fits(rest, t, k, k)) by {
            lemma_run(Pat::Digit, t, k);
        }
    }
    if d < t.len() && t[d as int] == '.' && d + 1 <= k <= run_to(Pat::Digit, t, d + 1) && m < d {
        assert(fits(rest, t, d, k));
    }
}

pub(in crate::spl) proof fn lemma_run_from(a: Pat, t: Text, i: nat, x: nat)
    requires
        i <= t.len(),
        i <= x <= run_to(a, t, i),
    ensures
        run_to(a, t, x) == run_to(a, t, i),
    decreases x - i,
{
    lemma_run(a, t, i);
    if i < x {
        lemma_run_from(a, t, i + 1, x);
    }
}

/// A text that starts with no digit and no point is neither.
pub(in crate::spl) proof fn lemma_leading_none(u: Text)
    requires
        u.len() > 0,
        ascii_digit(u[0]) == false,
        u[0] != '.',
    ensures
        !bare(u),
        !hex_whole(u),
{
    assert(leading(u) == 0);
    assert(u.skip(0) =~= u);
}

pub(in crate::spl) proof fn lemma_hex_fits(t: Text, m: nat)
    requires
        m <= t.len(),
    ensures
        fits(
            then(
                Pat::One('0'),
                Sign::Once,
                then(ex(), Sign::Once, then(hex_digits(), Sign::Some, Pat::Nothing)),
            ),
            t,
            m,
            t.len(),
        ) <==> hex_whole(t.skip(m as int)),
{
    let n = t.len();
    let digits = then(hex_digits(), Sign::Some, Pat::Nothing);
    let u = t.skip(m as int);
    lemma_one_then_fits(Pat::One('0'), then(ex(), Sign::Once, digits), t, m, n);
    if m < n {
        lemma_one_then_fits(ex(), digits, t, m + 1, n);
        assert(u[0] == t[m as int]);
        if m + 1 < n {
            lemma_few_has(t[m + 1int]);
            assert(u[1] == t[m + 1int]);
            lemma_some_fits(hex_digits(), t, m + 2, n);
            lemma_run(hex_digits(), t, m + 2);
            lemma_hex_run(t, m + 2);
            assert(u.skip(2) =~= t.skip((m + 2) as int));
        }
    }
}

pub(in crate::spl) proof fn lemma_bare_fits(t: Text, m: nat)
    requires
        m <= t.len(),
    ensures
        fits(decimal_pat(Pat::Nothing), t, m, t.len()) <==> bare(t.skip(m as int)),
{
    let n = t.len();
    let g = group(mantissa_pat());
    let tail = then(group(power_pat()), Sign::Maybe, Pat::Nothing);
    assert(decimal_pat(Pat::Nothing) == then(g, Sign::Once, tail));
    lemma_once_fits(g, tail, t, m, n);
    assert forall|k: nat| k <= n implies (#[trigger] fits(tail, t, k, n) <==> is_exponent(
        t.skip(k as int),
    )) by {
        lemma_maybe_fits(group(power_pat()), Pat::Nothing, t, k, n);
        lemma_power_fits(t, k);
        lemma_grouped_fits(power_pat(), t, k, n);
        assert(fits(Pat::Nothing, t, k, n) <==> k == n);
        assert(fits(Pat::Nothing, t, n, n));
        assert forall|x: nat| #[trigger] fits(Pat::Nothing, t, x, n) implies x == n by {}
    }
    assert forall|k: nat| fits(g, t, m, k) == #[trigger] fits(mantissa_pat(), t, m, k) by {
        lemma_grouped_fits(mantissa_pat(), t, m, k);
    }
    let u = t.skip(m as int);
    let d = run_to(Pat::Digit, t, m);
    lemma_run(Pat::Digit, t, m);
    lemma_digit_run(t, m);
    let more = u.skip(leading(u) as int);
    assert(more =~= t.skip(d as int));
    let dot = d < n && t[d as int] == '.';
    let e = if dot {
        run_to(Pat::Digit, t, d + 1)
    } else {
        d
    };
    if dot {
        lemma_run(Pat::Digit, t, d + 1);
        lemma_digit_run(t, d + 1);
        assert(more.skip(1) =~= t.skip((d + 1) as int));
        assert(more.skip(1).skip(leading(more.skip(1)) as int) =~= t.skip(e as int));
        assert(!is_exponent(t.skip(d as int)));
    }
    assert(bare(u) <==> is_exponent(t.skip(e as int)) && (m < d || d + 1 < e));
    // what follows the digits of a power is no digit and no point
    assert forall|k: nat| k < n && #[trigger] is_exponent(t.skip(k as int)) implies t[k as int]
        == 'e' || t[k as int] == 'E' by {
        assert(t.skip(k as int)[0] == t[k as int]);
    }
    if fits(decimal_pat(Pat::Nothing), t, m, n) {
        let k = choose|k: nat| #[trigger] fits(g, t, m, k) && fits(tail, t, k, n);
        assert(fits(mantissa_pat(), t, m, k));
        lemma_mantissa_fits(t, m, k);
        assert(is_exponent(t.skip(k as int)));
        if m < k < d {
            assert(has(Pat::Digit, t[k as int]));
        }
        if dot && d + 1 <= k < e {
            assert(has(Pat::Digit, t[k as int]));
        }
    }
    if bare(u) {
        lemma_mantissa_fits(t, m, e);
        assert(fits(g, t, m, e) && fits(tail, t, e, n));
    }
}

// ---- A mark before a number
/// A class or `\z` in a group: the end of the text, or a character that the class does not have.
pub(in crate::spl) proof fn lemma_no_more_leads(but: Seq<Item>, t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        leads(no_more(but), t, i) <==> i == t.len() || (i < t.len() && items_have(but, t[i as int])
            == false),
{
    let c = Pat::Class(true, but);
    lemma_wrapped(either(just(Pat::End), just(c)), t, i);
    lemma_either_leads(just(Pat::End), just(c), t, i);
    lemma_end_leads(t, i);
    lemma_one_item_leads(c, t, i);
}

/// What may stand after the zeros of a number that is 0.
pub(in crate::spl) open spec fn ends_zero(t: Text, z: nat) -> bool {
    z == t.len() || (z < t.len() && !ascii_digit(t[z as int]) && t[z as int] != 'x' && t[z as int]
        != 'X' && t[z as int] != '.') || (z < t.len() && t[z as int] == '.' && {
        let w = run_to(Pat::One('0'), t, z + 1);
        w == t.len() || !ascii_digit(t[w as int])
    })
}

pub(in crate::spl) proof fn lemma_point_end_leads(t: Text, z: nat)
    requires
        z <= t.len(),
    ensures
        ({
            let digits = Item::Range('0', '9');
            let point = then(
                Pat::Escaped('.'),
                Sign::Once,
                then(Pat::One('0'), Sign::Many, just(no_more(seq![digits]))),
            );
            let end = group(
                either(
                    just(Pat::End),
                    either(
                        just(
                            Pat::Class(
                                true,
                                seq![digits, Item::One('x'), Item::One('X'), Item::One('.')],
                            ),
                        ),
                        point,
                    ),
                ),
            );
            leads(end, t, z) <==> ends_zero(t, z)
        }),
{
    let zero = Pat::One('0');
    let digits = Item::Range('0', '9');
    let stop = no_more(seq![digits]);
    let last = just(stop);
    let point = then(Pat::Escaped('.'), Sign::Once, then(zero, Sign::Many, last));
    let others = Pat::Class(true, seq![digits, Item::One('x'), Item::One('X'), Item::One('.')]);
    let either_of = either(just(Pat::End), either(just(others), point));
    lemma_wrapped(either_of, t, z);
    lemma_either_leads(just(Pat::End), either(just(others), point), t, z);
    lemma_either_leads(just(others), point, t, z);
    lemma_end_leads(t, z);
    lemma_one_item_leads(others, t, z);
    lemma_one_leads(Pat::Escaped('.'), then(zero, Sign::Many, last), t, z);
    if z < t.len() {
        let c = t[z as int];
        assert(items_have(seq![digits, Item::One('x'), Item::One('X'), Item::One('.')], c) == (
        ascii_digit(c) || c == 'x' || c == 'X' || c == '.')) by {
            reveal_with_fuel(items_have, 5);
        }
        assert forall|m: nat| m < t.len() && has(zero, t[m as int]) implies !#[trigger] leads(
            last,
            t,
            m,
        ) by {
            lemma_wrapped(stop, t, m);
            lemma_no_more_leads(seq![digits], t, m);
            reveal_with_fuel(items_have, 2);
        }
        lemma_whole_run(zero, Sign::Many, last, t, z + 1);
        lemma_run(zero, t, z + 1);
        let w = run_to(zero, t, z + 1);
        lemma_wrapped(stop, t, w);
        lemma_no_more_leads(seq![digits], t, w);
        if w < t.len() {
            assert(items_have(seq![digits], t[w as int]) == ascii_digit(t[w as int])) by {
                reveal_with_fuel(items_have, 2);
            }
        }
    }
}

} // verus!
