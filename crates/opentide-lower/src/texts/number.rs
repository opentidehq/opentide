//! Numbers and versions in the texts of a query.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use opentide_mir::spelled::{characters, digits, part, writes_number};
use opentide_mir::{Value as Read, ceil, floor, read_number};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, ten_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, is_exponent, is_number, leading, read_number as formal_read, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;

#[cfg(verus_keep_ghost)]
use crate::lucene::meaning::digits_in;

#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

use super::is_letter;
#[cfg(verus_keep_ghost)]
use super::letter;

/// A number as a module holds one: a whole one, or a double as its bits.
#[verus_verify]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum Number {
    Whole(i64),
    Real(u64),
}

/// The number a text is, if it is one that `number_in` has.
#[verus_spec(r =>
    ensures
        number_in(text@) == match r {
            Some(Number::Whole(n)) => Some(Value::Int(n as int)),
            Some(Number::Real(bits)) => Some(Value::Real(bits)),
            None => None,
        },
)]
pub(crate) fn number(text: &str) -> Option<Number> {
    match read_number(text) {
        Some(Read::Int(n)) => Some(Number::Whole(n)),
        Some(Read::Real(bits)) => {
            if finite(bits) {
                Some(Number::Real(bits))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether a text is a number past every double.
#[verus_spec(r =>
    ensures
        r == past_doubles(text@),
)]
pub(crate) fn is_past_doubles(text: &str) -> bool {
    writes_number(characters(text).as_slice()) && read_number(text).is_none()
}

/// Whether the bits of a double are those of a number.
#[verus_spec(r =>
    ensures
        r == is_finite(bits),
)]
pub(crate) fn finite(bits: u64) -> bool {
    proof! {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        assert((bits >> 52) & 0x7ff == (bits / 0x10_0000_0000_0000) % 2048) by (bit_vector);
    }
    (bits >> 52) & 0x7ff != 0x7ff
}

/// The double of some bits.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.to_bits_spec() == bits,
)]
pub(crate) const fn double(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// The whole number of 64 bits that a text writes.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => int_in(text@) == Some(n as int),
            None => int_in(text@) is None,
        },
)]
pub(crate) fn int(text: &str) -> Option<i64> {
    match read_number(text) {
        Some(Read::Int(n)) => Some(n),
        _ => None,
    }
}

/// Whether a text is a whole number with no `+`.
#[verus_spec(r =>
    ensures
        r == whole_number(text@),
)]
pub(crate) fn is_whole(text: &str) -> bool {
    let s = characters(text);
    int(text).is_some() && (s.is_empty() || s[0] != '+')
}

/// The milliseconds a text is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => milliseconds_in(text@) == Some(n as int),
            None => milliseconds_in(text@) is None,
        },
)]
pub(crate) fn milliseconds(text: &str) -> Option<i64> {
    let s = characters(text);
    if s.is_empty() || s[0] == '0' || s[0] == '+' {
        return None;
    }
    let many = if s[0] == '-' { s.len() - 1 } else { s.len() };
    if many > 4 { int(text) } else { None }
}

/// Where a character first stands in a text; its end when it does not.
#[verus_spec(r =>
    ensures
        r == place(s@, c),
        r <= s@.len(),
        r < s@.len() ==> s@[r as int] == c,
        forall|i: int| 0 <= i < r ==> #[trigger] s@[i] != c,
)]
pub(crate) fn place_of(s: &[char], c: char) -> usize {
    let mut at: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            place(s@, c) == at + place(s@.skip(at as int), c),
            forall|i: int| 0 <= i < at ==> #[trigger] s@[i] != c,
        decreases s@.len() - at,
    ))]
    while at < s.len() && s[at] != c {
        proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(at + 1)); }
        at += 1;
    }
    at
}

/// The whole number that a text is whose fraction is only zeros.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => whole_in(text@) == Some(n as int),
            None => whole_in(text@) is None,
        },
)]
pub(crate) fn whole(text: &str) -> Option<i64> {
    let s = characters(text);
    let point = place_of(s.as_slice(), '.');
    if s.len() - point < 2 || !zeros_from(s.as_slice(), point + 1) {
        return None;
    }
    let before = part(s.as_slice(), 0, point);
    proof! { assert(s@.subrange(0, point as int) =~= s@.take(point as int)); }
    int(before.as_str())
}

/// Whether only zeros stand from a place on.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        r == forall|i: int| from <= i < s@.len() ==> #[trigger] s@[i] == '0',
)]
fn zeros_from(s: &[char], from: usize) -> bool {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            forall|k: int| from <= k < i ==> #[trigger] s@[k] == '0',
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if s[i] != '0' {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a number is past those of 64 bits.
#[verus_spec(r =>
    ensures
        r == past_all(text@),
)]
pub(crate) fn is_past(text: &str) -> bool {
    let s = characters(text);
    let s = s.as_slice();
    if !writes_number(s) {
        return false;
    }
    let (all, many, at) = mantissa(s);
    let power = exponent(s, at);
    // The first whole number that is.
    let first: u64 = if s[0] == '-' {
        0x8000_0000_0000_0001
    } else {
        0x8000_0000_0000_0000
    };
    // Where the point stands, counted from the first digit.
    let point = all.len() as i128 - many as i128 + power;
    proof! {
        let v = digits_value(all@);
        let exact = decimal_parts(s@).2;
        lemma_nineteen_places();
        lemma_digits_bound(all@);
        if exact > u64::MAX && power == u64::MAX + 1 {
            lemma_far_up(v, exact - many, first as nat);
            lemma_far_up(v, power - many, first as nat);
        } else if exact < -u64::MAX && power == -(u64::MAX + 1) {
            lemma_far_down(v, all@.len(), exact - many, first as nat);
            lemma_far_down(v, all@.len(), power - many, first as nat);
        }
    }
    passes(all.as_slice(), point, first)
}

/// The digits of a number, how many of them stand behind its point, and where
/// its exponent starts.
#[verus_spec(r =>
    requires
        is_number(s@),
    ensures
        r.0@ == decimal_parts(s@).0,
        r.1 == decimal_parts(s@).1,
        forall|i: int| 0 <= i < r.0@.len() ==> '0' <= #[trigger] r.0@[i] <= '9',
        r.2 <= s@.len(),
        r.1 <= r.2,
        is_exponent(s@.skip(r.2 as int)),
        decimal_parts(s@).2 == power_of(s@.skip(r.2 as int)),
)]
fn mantissa(s: &[char]) -> (Vec<char>, usize, usize) {
    let from = after_sign(s);
    let (end, at) = digits_and_fraction(s, from);
    let mut all = Vec::new();
    push_part(&mut all, s, from, end);
    let mut many: usize = 0;
    if end < at {
        many = at - (end + 1);
        push_part(&mut all, s, end + 1, at);
    }
    proof! {
        assert(s@.subrange(from as int, end as int) + Seq::empty() =~= s@.subrange(from as int, end as int));
        assert(Seq::<char>::empty() + s@.subrange(from as int, end as int) =~= s@.subrange(from as int, end as int));
        lemma_mantissa(s@, from as int, end as int, at as int, all@);
    }
    (all, many, at)
}

/// Where a number starts, after its sign.
#[verus_spec(r =>
    ensures
        r <= s@.len(),
        unsigned(s@) == s@.skip(r as int),
)]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus gives the number of a truth value no meaning"
)]
fn after_sign(s: &[char]) -> usize {
    let from: usize = if !s.is_empty() && (s[0] == '+' || s[0] == '-') {
        1
    } else {
        0
    };
    proof! { assert(unsigned(s@) =~= s@.skip(from as int)); }
    from
}

/// Where the digits from a place on end, and where those behind their point do: at the same
/// place when there is no point.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        are_parts(s@, from as int, r.0 as int, r.1 as int),
)]
fn digits_and_fraction(s: &[char], from: usize) -> (usize, usize) {
    let end = digits(s, from);
    let at = if end < s.len() && s[end] == '.' {
        digits(s, end + 1)
    } else {
        end
    };
    (end, at)
}

/// The exponent that stands from a place on: one past 64 bits is the first past
/// them.
#[verus_spec(r =>
    requires
        at <= s@.len(),
        is_exponent(s@.skip(at as int)),
    ensures
        ({
            let power = power_of(s@.skip(at as int));
            ||| r == power && -u64::MAX <= power <= u64::MAX
            ||| power > u64::MAX && r == u64::MAX + 1 && at + 20 <= s@.len()
            ||| power < -u64::MAX && r == -(u64::MAX + 1)
        }),
)]
fn exponent(s: &[char], at: usize) -> i128 {
    if at == s.len() {
        return 0;
    }
    let sign = at + 1;
    proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(sign as int)); }
    let signed = sign < s.len() && (s[sign] == '+' || s[sign] == '-');
    let start = if signed { sign + 1 } else { sign };
    proof! { assert(unsigned(s@.skip(sign as int)) =~= s@.skip(start as int)); }
    let last = digits(s, start);
    let size: i128 = match opentide_mir::spelled::whole(s, start, last) {
        Some(n) => i128::from(n),
        None => i128::from(u64::MAX) + 1,
    };
    proof! {
        let written = s@.subrange(start as int, last as int);
        assert(written =~= s@.skip(start as int));
        if digits_value(written) > u64::MAX {
            lemma_long(written);
        }
    }
    if s[sign] == '-' { -size } else { size }
}

/// Some characters of a text, after what is there.
#[verus_spec(
    requires
        from <= to <= s@.len(),
    ensures
        final(out)@ == old(out)@ + s@.subrange(from as int, to as int),
)]
fn push_part(out: &mut Vec<char>, s: &[char], from: usize, to: usize) {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            out@ == old(out)@ + s@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(s[i]);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + s@.subrange(from as int, i as int)); }
    }
    proof! { assert(out@ =~= old(out)@ + s@.subrange(from as int, to as int)); }
}

/// Whether the number that some digits write, with the point at a place counted
/// from the first of them, is this one or past it.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> '0' <= #[trigger] all@[i] <= '9',
        -0x1_0000_0000_0000_0000_0000 <= point <= 0x1_0000_0000_0000_0000_0000,
        1_000_000_000_000_000_000 <= first < 10_000_000_000_000_000_000,
    ensures
        r == past(digits_value(all@), point - all@.len(), first as nat),
)]
fn passes(all: &[char], point: i128, first: u64) -> bool {
    let at = leading_zeros(all);
    proof_decl! { let ghost rest = all@.skip(at as int); }
    proof! { lemma_nineteen_places(); }
    if at == all.len() {
        proof! {
            let shift = point - all@.len();
            if shift >= 0 {
                let p = ten_to(shift as nat);
                assert(0 * p == 0) by (nonlinear_arith);
            } else {
                lemma_grows(0, (-shift) as nat);
                let p = ten_to((-shift) as nat);
                assert(first * p >= p) by (nonlinear_arith)
                    requires
                        first >= 1,
                ;
            }
        }
        return false;
    }
    let places = point - at as i128;
    proof! { lemma_places(rest, point - all@.len(), first as nat); }
    if places != 19 {
        return places > 19;
    }
    let head = first_digits(all, at, 19);
    proof! { lemma_at_nineteen(rest, first as nat); }
    head >= first
}

/// Where the first digit stands that is no zero; the end where there is none.
/// The zeros before it write nothing.
#[verus_spec(r =>
    ensures
        r <= all@.len(),
        r < all@.len() ==> all@[r as int] != '0',
        r == all@.len() ==> all@.skip(r as int).len() == 0,
        digits_value(all@) == digits_value(all@.skip(r as int)),
)]
fn leading_zeros(all: &[char]) -> usize {
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            forall|i: int| 0 <= i < at ==> #[trigger] all@[i] == '0',
        decreases all@.len() - at,
    ))]
    while at < all.len() && all[at] == '0' {
        at += 1;
    }
    proof! {
        let (zeros, rest) = (all@.take(at as int), all@.skip(at as int));
        lemma_zeros(zeros);
        lemma_joined(zeros, rest);
        assert(zeros + rest =~= all@);
        let p = ten_to(rest.len());
        assert(0 * p == 0) by (nonlinear_arith);
    }
    at
}

/// The number that the first digits from a place write, so many of them, with zeros
/// for those that are not there.
#[verus_spec(r =>
    requires
        at <= all@.len(),
        count <= 19,
        forall|i: int| 0 <= i < all@.len() ==> '0' <= #[trigger] all@[i] <= '9',
    ensures
        r == digits_value(filled(all@.skip(at as int), count as nat)),
)]
fn first_digits(all: &[char], at: usize, count: usize) -> u64 {
    let mut head: u64 = 0;
    let mut k: usize = 0;
    proof_decl! { let ghost padded = filled(all@.skip(at as int), count as nat); }
    proof! { lemma_nineteen_places(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            forall|i: int| 0 <= i < all@.len() ==> '0' <= #[trigger] all@[i] <= '9',
            padded == filled(all@.skip(at as int), count as nat),
            k <= count <= 19,
            head == digits_value(padded.take(k as int)),
            head < ten_to(k as nat),
            ten_to(19) == 10_000_000_000_000_000_000,
        decreases count - k,
    ))]
    while k < count {
        let digit: u64 = if k < all.len() - at {
            u64::from(all[at + k] as u32 - 48)
        } else {
            0
        };
        proof! {
            assert(padded.take(k + 1).drop_last() =~= padded.take(k as int));
            assert(padded.take(k + 1).last() == padded[k as int]);
            lemma_grows(k as nat + 1, 19);
            assert(ten_to(k as nat + 1) == 10 * ten_to(k as nat));
        }
        head = 10 * head + digit;
        k += 1;
    }
    proof! { assert(padded.take(count as int) =~= padded); }
    head
}

/// How `cut_in` says a number is read.
#[verus_verify]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum Cutting {
    Nearest,
    Whole(i64),
    End(i64),
}

/// How a field of whole numbers reads a text that is a number with a fraction or an
/// exponent.
#[verus_spec(r =>
    ensures
        cut_in(text@) == match r {
            Cutting::Nearest => Cut::Nearest,
            Cutting::Whole(n) => Cut::Whole(n as int),
            Cutting::End(n) => Cut::End(n as int),
        },
)]
#[expect(
    clippy::cast_possible_wrap,
    reason = "Verus has no `cast_signed`, and the size is within 64 bits, as proved"
)]
pub(crate) fn cut(text: &str) -> Cutting {
    let Some(Read::Real(bits)) = read_number(text) else {
        return Cutting::Nearest;
    };
    if !finite(bits) || is_past(text) || !no_fraction(bits) {
        return Cutting::Nearest;
    }
    let s = characters(text);
    let (size, fraction) = cut_size(s.as_slice());
    let n: i64 = if s[0] != '-' {
        size as i64
    } else if size == 0x8000_0000_0000_0000 {
        i64::MIN
    } else {
        -(size as i64)
    };
    proof! { assert(n == cut_digits(text@)); }
    if (n == i64::MIN || n == i64::MAX) && fraction {
        return Cutting::End(n);
    }
    // The double has no fraction, so the whole number below it is the double.
    let below = floor(&Read::Real(bits));
    proof! {
        let (x, p) = (scaled(bits), two_to(1074) as int);
        lemma_two_to_grows(0, 1074);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, p);
        let q = x / p;
        assert(x == q * p) by (nonlinear_arith)
            requires
                x == p * q + x % p,
                x % p == 0,
        ;
        assert(q != n ==> x != n * p) by (nonlinear_arith)
            requires
                x == q * p,
                p > 0,
        ;
    }
    match below {
        Read::Int(m) if m == n => Cutting::Nearest,
        _ => Cutting::Whole(n),
    }
}

/// Whether the double of some bits is past 2 to the 53rd, on either side of 0.
#[verus_spec(r =>
    ensures
        r == (scaled(bits) > 0x20_0000_0000_0000 * two_to(1074) || scaled(bits) < -(0x20_0000_0000_0000 * two_to(1074))),
)]
pub(crate) fn past_whole(bits: u64) -> bool {
    let size = bits & 0x7fff_ffff_ffff_ffff;
    proof! {
        assert(bits & 0x7fff_ffff_ffff_ffff == bits % 0x8000_0000_0000_0000) by (bit_vector);
        assert(two_to(52) == 0x10_0000_0000_0000 && two_to(63) == 0x8000_0000_0000_0000) by (compute_only);
        assert(two_to(1) == 2 && two_to(2) == 4) by (compute_only);
        let power = (bits as nat / two_to(52) % 2048) as nat;
        let digits = bits as nat % two_to(52);
        assert(power == size / 0x10_0000_0000_0000 && digits == size % 0x10_0000_0000_0000) by {
            assert(bits / 0x10_0000_0000_0000 % 2048 == (bits % 0x8000_0000_0000_0000) / 0x10_0000_0000_0000) by (bit_vector);
            assert(bits % 0x10_0000_0000_0000 == (bits % 0x8000_0000_0000_0000) % 0x10_0000_0000_0000) by (bit_vector);
        }
        let unit = two_to(1074) as int;
        lemma_two_to_grows(0, 1074);
        let end = 0x20_0000_0000_0000 * unit;
        let magnitude: int = if power == 0 {
            digits as int
        } else {
            ((two_to(52) + digits) * two_to((power - 1) as nat)) as int
        };
        assert(scaled(bits) == magnitude || scaled(bits) == -magnitude);
        if power == 0 {
            assert(magnitude <= end) by (nonlinear_arith)
                requires
                    magnitude == digits,
                    digits < 0x10_0000_0000_0000,
                    end == 0x20_0000_0000_0000 * unit,
                    unit >= 1,
            ;
        } else if power <= 1075 {
            lemma_two_to_grows((power - 1) as nat, 1074);
            let p = two_to((power - 1) as nat) as int;
            assert(magnitude <= end) by (nonlinear_arith)
                requires
                    magnitude == (0x10_0000_0000_0000 + digits) * p,
                    digits < 0x10_0000_0000_0000,
                    0 <= p <= unit,
                    end == 0x20_0000_0000_0000 * unit,
            ;
        } else if power == 1076 {
            lemma_two_to(1074, 1);
            assert(magnitude > end <==> digits > 0) by (nonlinear_arith)
                requires
                    magnitude == (0x10_0000_0000_0000 + digits) * (unit * 2),
                    digits >= 0,
                    end == 0x20_0000_0000_0000 * unit,
                    unit >= 1,
            ;
        } else {
            lemma_two_to(1074, 2);
            lemma_two_to_grows(1076, (power - 1) as nat);
            let p = two_to((power - 1) as nat) as int;
            assert(magnitude > end) by (nonlinear_arith)
                requires
                    magnitude == (0x10_0000_0000_0000 + digits) * p,
                    digits >= 0,
                    p >= unit * 4,
                    end == 0x20_0000_0000_0000 * unit,
                    unit >= 1,
            ;
        }
    }
    size > 0x4340_0000_0000_0000
}

/// Whether the double of some bits has no fraction.
#[verus_spec(r =>
    ensures
        r == (scaled(bits) % (two_to(1074) as int) == 0),
)]
pub(crate) fn no_fraction(bits: u64) -> bool {
    proof! {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        assert((bits >> 52) & 0x7ff == (bits / 0x10_0000_0000_0000) % 2048) by (bit_vector);
        lemma_scaled(bits);
    }
    // From 2^52 on no double has a fraction.
    if (bits >> 52) & 0x7ff >= 1075 {
        return true;
    }
    // Below it, the whole numbers on both sides are of 64 bits.
    let of = Read::Real(bits);
    let (below, above) = (floor(&of), ceil(&of));
    proof! {
        let (x, p) = (scaled(bits), two_to(1074) as int);
        lemma_two_to_grows(0, 1074);
        lemma_sides(x, p, two_to(52) as int);
    }
    match (below, above) {
        (Read::Int(a), Read::Int(b)) => a == b,
        _ => false,
    }
}

/// What `cut_digits` says of a number, without its sign, and whether it has a fraction
/// where that is not zero.
#[verus_spec(r =>
    requires
        is_number(s@),
        !past_all(s@),
    ensures
        r.0 == moved(digits_value(decimal_parts(s@).0), decimal_parts(s@).2 - decimal_parts(s@).1),
        s@[0] == '-' ==> r.0 <= 0x8000_0000_0000_0000,
        s@[0] != '-' ==> r.0 < 0x8000_0000_0000_0000,
        r.0 > 0 ==> r.1 == has_fraction(s@),
)]
#[expect(
    clippy::cast_sign_loss,
    reason = "the places are more than none here, as proved"
)]
fn cut_size(s: &[char]) -> (u64, bool) {
    let (all, many, at) = mantissa(s);
    let power = exponent(s, at);
    // Where the point stands, counted from the first digit.
    let point = all.len() as i128 - many as i128 + power;
    let zeros = leading_zeros(all.as_slice());
    proof_decl! {
        let ghost v = digits_value(all@);
        let ghost exact = decimal_parts(s@).2;
        let ghost rest = all@.skip(zeros as int);
        let ghost first: nat = if s@[0] == '-' { 0x8000_0000_0000_0001 } else { 0x8000_0000_0000_0000 };
    }
    proof! {
        // A length is below 64 bits, so an exponent past them outweighs the point.
        assert(s@.len() == s.len());
        lemma_nineteen_places();
        lemma_moved_within(v, exact - many, first);
        if zeros == all@.len() {
            assert(rest =~= Seq::<char>::empty());
            lemma_moved_none(exact - many);
        }
    }
    if zeros == all.len() {
        return (0, false);
    }
    let places = point - zeros as i128;
    proof! {
        assert(rest[0] == all@[zeros as int]);
        lemma_least(rest);
        lemma_grows(0, (rest.len() - 1) as nat);
        lemma_digits_bound(rest);
        if exact > u64::MAX && power == u64::MAX + 1 {
            lemma_far_up(v, exact - many, first);
        }
        lemma_places(rest, exact - many, first);
    }
    if places <= 0 {
        proof! { lemma_moved_away(v, rest.len(), exact - many); }
        return (0, false);
    }
    proof! { lemma_filled(rest, places as nat); }
    let size = first_digits(all.as_slice(), zeros, places as usize);
    // The fraction is what stands from the point on.
    let from = if point < all.len() as i128 {
        point as usize
    } else {
        all.len()
    };
    let fraction = !zeros_from(all.as_slice(), from);
    proof! { lemma_fraction(all@, from as int, exact - many); }
    (size, fraction)
}

/// Whether a text begins as no number does.
#[verus_spec(r =>
    ensures
        r == no_number(text@),
)]
pub(crate) fn is_no_number(text: &str) -> bool {
    let s = characters(text);
    !s.is_empty() && is_letter(s[0]) && text != "NaN" && text != "Infinity"
}

/// Whether a text could be a version with more than one part.
#[verus_spec(r =>
    ensures
        r == is_version(text@),
)]
pub(crate) fn in_versions(text: &str) -> bool {
    let s = characters(text);
    let mut point = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s@ == text@,
            i <= s@.len(),
            point <==> exists|k: int| 0 <= k < i && #[trigger] s@[k] == '.',
            i > 0 ==> s@[0] != '.',
            i == s@.len() && i > 0 ==> s@.last() != '.',
            forall|k: int| 0 <= k < i ==> '0' <= #[trigger] s@[k] <= '9' || s@[k] == '.',
            forall|k: int| 0 < k < i ==> !(#[trigger] s@[k] == '.' && s@[k - 1] == '.'),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if s[i] == '.' {
            if i == 0 || i + 1 == s.len() || s[i - 1] == '.' {
                return false;
            }
            point = true;
        } else if !s[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    point
}

verus! {

/// The number a text is: digits with a sign, a point and an exponent, or none of
/// them, as a module reads one. `Infinity`, `NaN` and a hexadecimal number are none
/// here, though a field of fractions reads them, and so is one past every double.
pub open spec fn number_in(text: Text) -> Option<Value> {
    match formal_read(text) {
        Some(Value::Real(bits)) if !is_finite(bits) => None,
        of => of,
    }
}

/// Whether a text is a number past every double, `1e400`: Java reads it as infinite, so
/// every number is before it.
pub closed spec fn past_doubles(text: Text) -> bool {
    is_number(text) && formal_read(text) is None
}

/// The whole number of 64 bits that a sign and digits write.
pub closed spec fn int_in(text: Text) -> Option<int> {
    match formal_read(text) {
        Some(Value::Int(n)) => Some(n),
        _ => None,
    }
}

/// Whether a text is digits, with a `-` before them or not, and one of 64 bits.
pub closed spec fn whole_number(text: Text) -> bool {
    int_in(text) is Some && text[0] != '+'
}

/// The milliseconds a text is: a whole number of five digits or more, for one of
/// four is a year. One that begins with a `0` or a `+` is a text.
pub closed spec fn milliseconds_in(text: Text) -> Option<int> {
    if text.len() > 0 && text[0] != '0' && text[0] != '+' && unsigned(text).len() > 4 {
        int_in(text)
    } else {
        None
    }
}

/// The whole number that a text is whose fraction is only zeros.
pub closed spec fn whole_in(text: Text) -> Option<int> {
    let point = place(text, '.');
    if point + 1 < text.len() && forall|i: int|
        point < i < text.len() ==> #[trigger] text[i] == '0' {
        int_in(text.take(point as int))
    } else {
        None
    }
}

/// The digits of a number, those behind its point too, how many of them those are,
/// and its exponent.
pub closed spec fn decimal_parts(text: Text) -> (Text, nat, int) {
    let body = unsigned(text);
    let whole = leading(body);
    let rest = body.skip(whole as int);
    let many: nat = if rest.len() > 0 && rest[0] == '.' {
        leading(rest.skip(1))
    } else {
        0
    };
    let power = if rest.len() > 0 && rest[0] == '.' {
        rest.skip(1 + many as int)
    } else {
        rest
    };
    let digits = body.take(whole as int) + rest.subrange(1, 1 + many as int);
    (
        if many == 0 {
            body.take(whole as int)
        } else {
            digits
        },
        many,
        power_of(power),
    )
}

/// Whether a number is past those of 64 bits, by what its digits write and not by the
/// double nearest to it. Its fraction is cut: measured, `9223372036854775807.5` is within
/// them and `9223372036854775808` "out of range".
pub closed spec fn past_all(text: Text) -> bool {
    is_number(text) && {
        let (digits, many, power) = decimal_parts(text);
        // The first whole number that is.
        let first: int = if text[0] == '-' {
            0x8000_0000_0000_0001
        } else {
            0x8000_0000_0000_0000
        };
        let shift = power - many;
        if shift >= 0 {
            digits_value(digits) * ten_to(shift as nat) >= first
        } else {
            digits_value(digits) >= first * ten_to((-shift) as nat)
        }
    }
}

/// No empty text is a number past 64 bits.
pub proof fn lemma_past_is_written(text: Text)
    requires
        past_all(text),
    ensures
        text.len() > 0,
{
}

/// The digits of a whole number past 64 signed bits are a number past 64 bits, of
/// more than six digits.
pub proof fn lemma_past_bits_is_past(n: nat)
    requires
        n > i64::MAX,
    ensures
        past_all(decimal(n)),
        digits_in(decimal(n)) > 6,
{
    let text = decimal(n);
    lemma_decimal(n);
    lemma_all_digits(text);
    reveal_with_fuel(decimal, 7);
    assert(text.len() > 6);
    assert(unsigned(text) == text);
    assert(text.skip(text.len() as int) =~= Seq::empty());
    assert(text.take(text.len() as int) =~= text);
    assert(ten_to(0) == 1);
    assert(digits_value(text) * ten_to(0) == n);
}

/// A text of digits leads with all of them, and has that many.
proof fn lemma_all_digits(text: Text)
    requires
        forall|i: int| 0 <= i < text.len() ==> '0' <= #[trigger] text[i] && text[i] <= '9',
    ensures
        leading(text) == text.len(),
        digits_in(text) == text.len(),
    decreases text.len(),
{
    if text.len() > 0 {
        let (rest, first) = (text.skip(1), text.drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies '0' <= #[trigger] rest[i] && rest[i]
            <= '9' by {
            assert(rest[i] == text[i + 1]);
        }
        assert forall|i: int| 0 <= i < first.len() implies '0' <= #[trigger] first[i] && first[i]
            <= '9' by {
            assert(first[i] == text[i]);
        }
        lemma_all_digits(rest);
        lemma_all_digits(first);
        assert(text.last() == text[text.len() - 1]);
    }
}

/// How a field of whole numbers reads a number that is written with a fraction or an
/// exponent.
pub ghost enum Cut {
    /// As the double nearest to it, or it is no such number.
    Nearest,
    /// As another whole number: the nearest double has no fraction and is not what the
    /// digits write.
    Whole(int),
    /// As this one, an end of 64 bits, and a fraction that is not zero puts the number
    /// past it: a range cuts it, and `:` finds nothing.
    End(int),
}

/// How such a field reads a text. Elasticsearch looks at the nearest double for a
/// fraction, and where that has none compares the whole number that the digits write:
/// measured, `9007199254740993.5` is `9007199254740993`.
pub closed spec fn cut_in(text: Text) -> Cut {
    match formal_read(text) {
        Some(Value::Real(bits)) if is_finite(bits) && !past_all(text) && scaled(bits) % (two_to(
            1074,
        ) as int) == 0 => {
            let n = cut_digits(text);
            if (n == i64::MIN || n == i64::MAX) && has_fraction(text) {
                Cut::End(n)
            } else if scaled(bits) == n * two_to(1074) {
                Cut::Nearest
            } else {
                Cut::Whole(n)
            }
        },
        _ => Cut::Nearest,
    }
}

/// The whole number that the digits of a number write, its fraction cut towards zero.
spec fn cut_digits(text: Text) -> int {
    let (digits, many, power) = decimal_parts(text);
    let size = moved(digits_value(digits), power - many);
    if text[0] == '-' {
        -(size as int)
    } else {
        size as int
    }
}

/// Whether the digits behind the point of a number, its exponent counted, are not all
/// zeros: what they write is more than their whole part moved back.
spec fn has_fraction(text: Text) -> bool {
    let (digits, many, power) = decimal_parts(text);
    let shift = power - many;
    shift < 0 && digits_value(digits) != moved(digits_value(digits), shift) * ten_to(
        (-shift) as nat,
    )
}

/// The whole part of a value whose point is moved by so many places.
spec fn moved(value: nat, places: int) -> nat {
    if places >= 0 {
        value * ten_to(places as nat)
    } else {
        value / ten_to((-places) as nat)
    }
}

/// Whether a text begins as no number does. Java reads more as one than digits: `7d`,
/// `.5` and `NaN`.
pub closed spec fn no_number(text: Text) -> bool {
    text.len() > 0 && letter(text[0]) && text != "NaN"@ && text != "Infinity"@
}

/// Whether a text could be a version with more than one part: digits with single points
/// between them.
pub closed spec fn is_version(text: Text) -> bool {
    &&& text.contains('.')
    &&& text[0] != '.' && text.last() != '.'
    &&& forall|i: int| 0 <= i < text.len() ==> '0' <= #[trigger] text[i] <= '9' || text[i] == '.'
    &&& forall|i: int| 0 < i < text.len() ==> !(#[trigger] text[i] == '.' && text[i - 1] == '.')
}

/// The exponent that an end of a number writes, 0 for none.
spec fn power_of(power: Text) -> int {
    if power.len() == 0 {
        0
    } else if power[1] == '-' {
        -(digits_value(unsigned(power.skip(1))) as int)
    } else {
        digits_value(unsigned(power.skip(1))) as int
    }
}

/// Whether digits stand from a place to an end, and from the point that stands there, if one
/// does, to the last of these places.
spec fn are_parts(s: Text, from: int, end: int, at: int) -> bool {
    &&& 0 <= from <= end <= at <= s.len()
    &&& leading(s.skip(from)) == end - from
    &&& if end < s.len() && s[end] == '.' {
        end < at && leading(s.skip(end + 1)) == at - end - 1
    } else {
        at == end
    }
    &&& forall|i: int| from <= i < end ==> '0' <= #[trigger] s[i] && s[i] <= '9'
    &&& forall|i: int| end < i < at ==> '0' <= #[trigger] s[i] && s[i] <= '9'
}

/// What the digits of such a number are, all of them after each other.
proof fn lemma_mantissa(s: Text, from: int, end: int, at: int, all: Text)
    requires
        is_number(s),
        unsigned(s) == s.skip(from),
        are_parts(s, from, end, at),
        all == s.subrange(from, end) + if end < at {
            s.subrange(end + 1, at)
        } else {
            Seq::empty()
        },
    ensures
        all == decimal_parts(s).0,
        decimal_parts(s).1 == if end < at {
            at - end - 1
        } else {
            0
        },
        forall|i: int| 0 <= i < all.len() ==> '0' <= #[trigger] all[i] <= '9',
        is_exponent(s.skip(at)),
        decimal_parts(s).2 == power_of(s.skip(at)),
{
    lemma_parts(s, from, end, at);
    assert forall|i: int| 0 <= i < all.len() implies '0' <= #[trigger] all[i] <= '9' by {
        if i < end - from {
            assert(all[i] == s[from + i]);
        } else {
            assert(all[i] == s[end + 1 + (i - (end - from))]);
        }
    }
}

/// What `decimal_parts` says of a number whose digits, point and end stand at
/// these places.
proof fn lemma_parts(s: Text, from: int, end: int, at: int)
    requires
        is_number(s),
        0 <= from <= end <= at <= s.len(),
        unsigned(s) == s.skip(from),
        leading(s.skip(from)) == end - from,
        if end < s.len() && s[end] == '.' {
            end < at && leading(s.skip(end + 1)) == at - end - 1
        } else {
            at == end
        },
    ensures
        ({
            let point = end < s.len() && s[end] == '.';
            let fraction = if point {
                s.subrange(end + 1, at)
            } else {
                Seq::empty()
            };
            &&& decimal_parts(s).0 == s.subrange(from, end) + fraction
            &&& decimal_parts(s).1 == fraction.len()
            &&& is_exponent(s.skip(at))
            &&& decimal_parts(s).2 == power_of(s.skip(at))
        }),
{
    let body = s.skip(from);
    let rest = body.skip(end - from);
    assert(rest =~= s.skip(end));
    assert(body.take(end - from) =~= s.subrange(from, end));
    if end < s.len() && s[end] == '.' {
        let many = at - end - 1;
        assert(rest.skip(1) =~= s.skip(end + 1));
        assert(s.skip(end + 1).skip(many) =~= s.skip(at));
        assert(rest.subrange(1, 1 + many) =~= s.subrange(end + 1, at));
        assert(rest.skip(1 + many) =~= s.skip(at));
    }
    let many = decimal_parts(s).1;
    assert(decimal_parts(s).0 =~= s.subrange(from, end) + if end < s.len() && s[end] == '.' {
        s.subrange(end + 1, at)
    } else {
        Seq::empty()
    });
}

/// Whether a value, moved by so many places, is this one or past it.
spec fn past(value: nat, places: int, first: nat) -> bool {
    if places >= 0 {
        value * ten_to(places as nat) >= first
    } else {
        value >= first * ten_to((-places) as nat)
    }
}

/// The first digits of some, so many of them, with zeros for those that are not there.
spec fn filled(digits: Text, count: nat) -> Text {
    Seq::new(
        count,
        |i: int|
            if i < digits.len() {
                digits[i]
            } else {
                '0'
            },
    )
}

/// More places, a greater power of ten.
proof fn lemma_grows(few: nat, many: nat)
    requires
        few <= many,
    ensures
        1 <= ten_to(few) <= ten_to(many),
    decreases many,
{
    if few < many {
        lemma_grows(few, (many - 1) as nat);
    } else if few > 0 {
        lemma_grows((few - 1) as nat, (few - 1) as nat);
    }
}

/// The powers of ten about the most of 64 bits.
proof fn lemma_nineteen_places()
    ensures
        ten_to(18) == 1_000_000_000_000_000_000,
        ten_to(19) == 10_000_000_000_000_000_000,
{
    reveal_with_fuel(ten_to, 20);
}

/// Powers of ten multiply.
proof fn lemma_times(a: nat, b: nat)
    ensures
        ten_to(a + b) == ten_to(a) * ten_to(b),
    decreases b,
{
    if b > 0 {
        lemma_times(a, (b - 1) as nat);
        let (x, y) = (ten_to(a), ten_to((b - 1) as nat));
        assert(ten_to(a + b) == 10 * ten_to((a + b - 1) as nat));
        assert(10 * (x * y) == x * (10 * y)) by (nonlinear_arith);
    } else {
        assert(ten_to(a) * 1 == ten_to(a));
    }
}

/// What digits after digits write.
proof fn lemma_joined(a: Text, b: Text)
    ensures
        digits_value(a + b) == digits_value(a) * ten_to(b.len()) + digits_value(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(digits_value(a) * 1 == digits_value(a));
    } else {
        lemma_joined(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let (x, y) = (digits_value(a), ten_to((b.len() - 1) as nat));
        assert(10 * (x * y) == x * (10 * y)) by (nonlinear_arith);
    }
}

/// So many digits write less than that power of ten.
proof fn lemma_digits_bound(s: Text)
    requires
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
    ensures
        digits_value(s) < ten_to(s.len()),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        lemma_digits_bound(s.drop_last());
    }
}

/// Zeros write nothing.
proof fn lemma_zeros(s: Text)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == '0',
    ensures
        digits_value(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        lemma_zeros(s.drop_last());
    }
}

/// Digits that do not begin with a zero write that power of ten at least.
proof fn lemma_least(s: Text)
    requires
        s.len() > 0,
        s[0] != '0',
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
    ensures
        digits_value(s) >= ten_to((s.len() - 1) as nat),
{
    let (first, rest) = (s.take(1), s.skip(1));
    assert(first + rest =~= s);
    lemma_joined(first, rest);
    assert(first.drop_last() =~= Seq::<char>::empty());
    assert(first.last() == s[0]);
    assert(digits_value(first.drop_last()) == 0);
    let (v, p) = (digits_value(first), ten_to(rest.len()));
    assert(v >= 1);
    assert(v * p >= p) by (nonlinear_arith)
        requires
            v >= 1,
    ;
}

/// More than 64 bits hold takes twenty digits.
proof fn lemma_long(s: Text)
    requires
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
        digits_value(s) > u64::MAX,
    ensures
        s.len() >= 20,
{
    lemma_digits_bound(s);
    lemma_nineteen_places();
    if s.len() < 20 {
        lemma_grows(s.len(), 19);
    }
}

/// Moved nineteen places or more, any value but 0 is past.
proof fn lemma_far_up(value: nat, places: int, first: nat)
    requires
        places >= 19,
        1 <= first < ten_to(19),
    ensures
        past(value, places, first) == (value > 0),
{
    lemma_grows(19, places as nat);
    let p = ten_to(places as nat);
    assert(value > 0 ==> value * p >= p) by (nonlinear_arith);
    assert(value == 0 ==> value * p == 0) by (nonlinear_arith);
}

/// Moved back past all its digits, a value is not past.
proof fn lemma_far_down(value: nat, long: nat, places: int, first: nat)
    requires
        value < ten_to(long),
        -places >= long,
        places < 0,
        first >= 1,
    ensures
        !past(value, places, first),
{
    lemma_grows(long, (-places) as nat);
    let p = ten_to((-places) as nat);
    assert(first * p >= p) by (nonlinear_arith)
        requires
            first >= 1,
    ;
}

/// Where the point stands after fewer than nineteen digits the number is not
/// past, and after more it is.
proof fn lemma_places(digits: Text, places: int, first: nat)
    requires
        digits.len() > 0,
        digits[0] != '0',
        forall|i: int| 0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9',
        ten_to(18) <= first < ten_to(19),
    ensures
        digits.len() + places < 19 ==> !past(digits_value(digits), places, first),
        digits.len() + places > 19 ==> past(digits_value(digits), places, first),
{
    let (value, long) = (digits_value(digits), digits.len());
    let point = long + places;
    lemma_digits_bound(digits);
    lemma_least(digits);
    lemma_nineteen_places();
    if places >= 0 {
        let p = ten_to(places as nat);
        lemma_grows(0, places as nat);
        if point < 19 {
            lemma_times(long, places as nat);
            lemma_grows(point as nat, 18);
            let top = ten_to(long);
            assert(value * p < top * p) by (nonlinear_arith)
                requires
                    value < top,
                    p >= 1,
            ;
        } else if point > 19 {
            lemma_times((long - 1) as nat, places as nat);
            lemma_grows(19, (point - 1) as nat);
            let low = ten_to((long - 1) as nat);
            assert(value * p >= low * p) by (nonlinear_arith)
                requires
                    value >= low,
            ;
        }
    } else {
        let back = (-places) as nat;
        let p = ten_to(back);
        lemma_grows(0, back);
        if point < 19 {
            lemma_times(18, back);
            lemma_grows(long, 18 + back);
            let low = ten_to(18);
            assert(first * p >= low * p) by (nonlinear_arith)
                requires
                    first >= low,
            ;
        } else if point > 19 {
            lemma_times(19, back);
            lemma_grows(19 + back, (long - 1) as nat);
            let top = ten_to(19);
            assert(first * p < top * p) by (nonlinear_arith)
                requires
                    first < top,
                    p >= 1,
            ;
        }
    }
}

/// Where the point stands after nineteen digits, those say whether the number is past.
proof fn lemma_at_nineteen(digits: Text, first: nat)
    requires
        digits.len() > 0,
        forall|i: int| 0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9',
    ensures
        past(digits_value(digits), 19 - digits.len(), first) == (digits_value(filled(digits, 19))
            >= first),
{
    let head = digits_value(filled(digits, 19));
    let long = digits.len();
    if long <= 19 {
        let fill = Seq::new((19 - long) as nat, |i: int| '0');
        assert(digits + fill =~= filled(digits, 19));
        lemma_joined(digits, fill);
        lemma_zeros(fill);
    } else {
        let (front, tail) = (digits.take(19), digits.skip(19));
        assert(front =~= filled(digits, 19));
        assert(front + tail =~= digits);
        lemma_joined(front, tail);
        lemma_digits_bound(tail);
        let p = ten_to(tail.len());
        assert(head >= first ==> head * p >= first * p) by (nonlinear_arith);
        assert(head < first ==> head * p + p <= first * p) by (nonlinear_arith);
    }
}

/// So many digits, with zeros for those that are not there, write the whole part of
/// the value with its point moved to there.
proof fn lemma_filled(digits: Text, count: nat)
    requires
        forall|i: int| 0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9',
    ensures
        digits_value(filled(digits, count)) == moved(digits_value(digits), count - digits.len()),
{
    let long = digits.len();
    if count >= long {
        let fill = Seq::new((count - long) as nat, |i: int| '0');
        assert(digits + fill =~= filled(digits, count));
        lemma_joined(digits, fill);
        lemma_zeros(fill);
    } else {
        let (front, tail) = (digits.take(count as int), digits.skip(count as int));
        assert(front =~= filled(digits, count));
        assert(front + tail =~= digits);
        lemma_joined(front, tail);
        lemma_digits_bound(tail);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            digits_value(digits) as int,
            ten_to(tail.len()) as int,
            digits_value(front) as int,
            digits_value(tail) as int,
        );
    }
}

/// Digits with one that is no zero write more than none.
proof fn lemma_some_digit(s: Text, i: int)
    requires
        0 <= i < s.len(),
        s[i] != '0',
        forall|k: int| 0 <= k < s.len() ==> '0' <= #[trigger] s[k] <= '9',
    ensures
        digits_value(s) > 0,
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_some_digit(s.drop_last(), i);
    } else {
        assert(s.last() == s[i]);
    }
}

/// With the point so that the fraction starts at a place, it is not zero exactly where
/// a digit from there on is none.
proof fn lemma_fraction(all: Text, from: int, shift: int)
    requires
        0 <= from <= all.len(),
        forall|k: int| 0 <= k < all.len() ==> '0' <= #[trigger] all[k] <= '9',
        from < all.len() ==> shift == from - all.len(),
        from == all.len() ==> shift >= 0,
    ensures
        (shift < 0 && digits_value(all) != moved(digits_value(all), shift) * ten_to(
            (-shift) as nat,
        )) == !(forall|i: int| from <= i < all.len() ==> #[trigger] all[i] == '0'),
{
    if from < all.len() {
        let (front, tail) = (all.take(from), all.skip(from));
        assert(front + tail =~= all);
        lemma_joined(front, tail);
        lemma_digits_bound(tail);
        let p = ten_to(tail.len());
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            digits_value(all) as int,
            p as int,
            digits_value(front) as int,
            digits_value(tail) as int,
        );
        if forall|i: int| from <= i < all.len() ==> #[trigger] all[i] == '0' {
            assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == '0' by {
                assert(tail[i] == all[from + i]);
            }
            lemma_zeros(tail);
        } else {
            let i = choose|i: int| from <= i < all.len() && #[trigger] all[i] != '0';
            assert(tail[i - from] == all[i]);
            lemma_some_digit(tail, i - from);
        }
    }
}

/// Where a value is not past a number, its whole part is below it.
proof fn lemma_moved_within(value: nat, places: int, first: nat)
    ensures
        !past(value, places, first) ==> moved(value, places) < first,
{
    if places < 0 && !past(value, places, first) {
        let p = ten_to((-places) as nat);
        lemma_grows(0, (-places) as nat);
        assert(value / p < first) by (nonlinear_arith)
            requires
                value < first * p,
                p >= 1,
        ;
    }
}

/// No value stays none, wherever its point goes.
proof fn lemma_moved_none(places: int)
    ensures
        moved(0, places) == 0,
{
    if places >= 0 {
        let p = ten_to(places as nat);
        assert(0 * p == 0) by (nonlinear_arith);
    } else {
        lemma_grows(0, (-places) as nat);
    }
}

/// With its point moved back past all its digits, a value has no whole part.
proof fn lemma_moved_away(value: nat, long: nat, places: int)
    requires
        value < ten_to(long),
        long > 0,
        long + places <= 0,
    ensures
        moved(value, places) == 0,
{
    lemma_grows(long, (-places) as nat);
    vstd::arithmetic::div_mod::lemma_basic_div(value as int, ten_to((-places) as nat) as int);
}

/// More places, a greater power of two.
proof fn lemma_two_to_grows(few: nat, many: nat)
    requires
        few <= many,
    ensures
        1 <= two_to(few) <= two_to(many),
    decreases many,
{
    if few < many {
        lemma_two_to_grows(few, (many - 1) as nat);
    } else if few > 0 {
        lemma_two_to_grows((few - 1) as nat, (few - 1) as nat);
    }
}

/// Powers of two multiply.
proof fn lemma_two_to(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
    decreases b,
{
    if b > 0 {
        lemma_two_to(a, (b - 1) as nat);
        let (x, y) = (two_to(a), two_to((b - 1) as nat));
        assert(two_to(a + b) == 2 * two_to((a + b - 1) as nat));
        assert(2 * (x * y) == x * (2 * y)) by (nonlinear_arith);
    } else {
        assert(two_to(a) * 1 == two_to(a));
    }
}

/// A double from 2^52 on is a whole number of ones, and one below it is within 2^52.
proof fn lemma_scaled(bits: u64)
    ensures
        bits as nat / two_to(52) % 2048 >= 1075 ==> scaled(bits) % (two_to(1074) as int) == 0,
        bits as nat / two_to(52) % 2048 < 1075 ==> -(two_to(52) * two_to(1074)) <= scaled(bits)
            <= two_to(52) * two_to(1074),
{
    let power = bits as nat / two_to(52) % 2048;
    lemma_two_to_grows(0, 52);
    let digits = bits as nat % two_to(52);
    let one = two_to(1074);
    lemma_two_to_grows(0, 1074);
    let size: nat = if power == 0 {
        digits
    } else {
        (two_to(52) + digits) * two_to((power - 1) as nat)
    };
    assert(scaled(bits) == size || scaled(bits) == -(size as int));
    if power >= 1075 {
        lemma_two_to(1074, (power - 1075) as nat);
        let (m, k) = (two_to(52) + digits, two_to((power - 1075) as nat));
        let times = m * k;
        assert(size == times * one) by (nonlinear_arith)
            requires
                size == m * (one * k),
                times == m * k,
        ;
        let back = -(times as int);
        assert(back * one == -(size as int)) by (nonlinear_arith)
            requires
                size == times * one,
                back == -(times as int),
        ;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(times as int, one as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(back, one as int);
    } else if power > 0 {
        let low = two_to((power - 1) as nat);
        let half = two_to(1073);
        lemma_two_to_grows((power - 1) as nat, 1073);
        assert(one == 2 * half);
        let (m, top) = (two_to(52) + digits, two_to(52));
        assert(size <= top * one) by (nonlinear_arith)
            requires
                size == m * low,
                m <= 2 * top,
                low <= half,
                one == 2 * half,
        ;
    } else {
        let top = two_to(52);
        assert(size <= top * one) by (nonlinear_arith)
            requires
                size < top,
                one >= 1,
        ;
    }
}

/// The whole numbers on both sides of a fraction are one where it is whole.
proof fn lemma_sides(x: int, one: int, most: int)
    requires
        one > 0,
        -(most * one) <= x <= most * one,
    ensures
        -most <= x / one <= most,
        -most <= -((-x) / one) <= most,
        (x / one == -((-x) / one)) == (x % one == 0),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, one);
    vstd::arithmetic::div_mod::lemma_mod_bound(x, one);
    let (q, r) = (x / one, x % one);
    assert(-most <= q <= most) by (nonlinear_arith)
        requires
            x == one * q + r,
            0 <= r < one,
            -(most * one) <= x <= most * one,
    ;
    if r == 0 {
        assert((-q) * one == -x) by (nonlinear_arith)
            requires
                x == one * q,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-x, one, -q, 0);
    } else {
        assert((-q - 1) * one + (one - r) == -x) by (nonlinear_arith)
            requires
                x == one * q + r,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-x, one, -q - 1, one - r);
        assert(q < most) by (nonlinear_arith)
            requires
                x == one * q + r,
                0 < r,
                x <= most * one,
                one > 0,
        ;
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers() {
        let cases = [
            ("5", Some(Number::Whole(5))),
            ("-5", Some(Number::Whole(-5))),
            ("+5", Some(Number::Whole(5))),
            (
                "9223372036854775808",
                Some(Number::Real(9_223_372_036_854_775_808f64.to_bits())),
            ),
            ("1.5", Some(Number::Real(1.5f64.to_bits()))),
            ("7.", Some(Number::Real(7f64.to_bits()))),
            (".5", Some(Number::Real(0.5f64.to_bits()))),
            ("-2e3", Some(Number::Real((-2000f64).to_bits()))),
            ("1e400", None),
            ("-1e400", None),
            ("NaN", None),
            ("Infinity", None),
            ("0x1", None),
            ("", None),
        ];
        for (text, is) in cases {
            assert_eq!(number(text), is, "{text}");
        }
        for text in ["1e400", "-1e400", "1.8e308"] {
            assert!(is_past_doubles(text), "{text}");
        }
        for text in ["1.7e308", "5", "NaN", "Infinity", ""] {
            assert!(!is_past_doubles(text), "{text}");
        }
    }

    #[test]
    fn whole_numbers() {
        let cases = [
            ("7", Some(7), true),
            ("-7", Some(-7), true),
            ("+7", Some(7), false),
            ("007", Some(7), true),
            ("9223372036854775807", Some(i64::MAX), true),
            ("9223372036854775808", None, false),
            ("1.0", None, false),
            ("1e2", None, false),
            ("-", None, false),
            ("", None, false),
        ];
        for (text, is, plain) in cases {
            assert_eq!(int(text), is, "{text}");
            assert_eq!(is_whole(text), plain, "{text}");
        }
    }

    #[test]
    fn epoch_milliseconds() {
        let cases = [
            ("10000", Some(10_000)),
            ("-10000", Some(-10_000)),
            ("1000", None),
            ("-1000", None),
            ("+10000", None),
            ("010000", None),
            ("10000.5", None),
            ("-", None),
            ("", None),
        ];
        for (text, is) in cases {
            assert_eq!(milliseconds(text), is, "{text}");
        }
    }

    #[test]
    fn zero_fractions() {
        let cases = [
            ("1.0", Some(1)),
            ("-12.000", Some(-12)),
            ("+1.0", Some(1)),
            ("1.", None),
            ("1", None),
            (".0", None),
            ("1.01", None),
            ("1.10", None),
            ("1.0.0", None),
            ("x.0", None),
            ("", None),
        ];
        for (text, is) in cases {
            assert_eq!(whole(text), is, "{text}");
        }
    }

    #[test]
    fn past_64_bits() {
        let past = [
            "9223372036854775808",
            "9223372036854775808.5",
            "92233720368547758080e-1",
            "+9223372036854775808",
            "-9223372036854775809",
            "10000000000000000000",
            "1.5e300",
            "0.1e20",
            "1e19",
            "1E+19",
            "1e99999999999999999999999999",
            "-1e99999999999999999999999999",
            "1e18446744073709551615",
        ];
        for text in past {
            assert!(is_past(text), "{text}");
        }
        let within = [
            "9223372036854775807",
            "9223372036854775807.0",
            // The fraction is cut.
            "9223372036854775807.5",
            "9223372036854775807.0000000001",
            "-9223372036854775808.5",
            "92233720368547758070001e-4",
            "9223372036854775807.99999999999",
            "0009223372036854775807",
            "-9223372036854775808",
            "-9223372036854775808.0",
            "92233720368547758070000e-4",
            "922337203685477580.7e1",
            "999999999999999999.9",
            "1e18",
            "0.9e19",
            "0e999",
            "0",
            "-0.000",
            "0e99999999999999999999999999",
            "1e-400",
            "1e-99999999999999999999999999",
            "99999999999999999999999e-18446744073709551615",
            "NaN",
            "Infinity",
            "1e19x",
            "",
        ];
        for text in within {
            assert!(!is_past(text), "{text}");
        }
    }

    #[test]
    fn how_a_whole_number_field_cuts() {
        use Cutting::{End, Nearest, Whole};
        let (least, most) = (i64::MIN, i64::MAX);
        let cases = [
            // The nearest double has no fraction and is not what the digits write.
            ("9007199254740993e0", Whole(9_007_199_254_740_993)),
            ("9007199254740993.0", Whole(9_007_199_254_740_993)),
            ("90071992547409930e-1", Whole(9_007_199_254_740_993)),
            ("9007199254740993.5", Whole(9_007_199_254_740_993)),
            ("-9007199254740993.5", Whole(-9_007_199_254_740_993)),
            ("-7046605364630883.5", Whole(-7_046_605_364_630_883)),
            ("4.9999999999999999999", Whole(4)),
            ("-4.9999999999999999999", Whole(-4)),
            ("0.99999999999999999999", Whole(0)),
            ("-0.99999999999999999999", Whole(0)),
            ("9007199254740991.5", Whole(9_007_199_254_740_991)),
            ("+9007199254740993.0", Whole(9_007_199_254_740_993)),
            (
                "000000000000000000009007199254740993.0",
                Whole(9_007_199_254_740_993),
            ),
            (
                "0.0000000000000000000009007199254740993e37",
                Whole(9_007_199_254_740_993),
            ),
            (
                "900719925474099300000000000000000000e-20",
                Whole(9_007_199_254_740_993),
            ),
            ("1234567890123456789.5", Whole(1_234_567_890_123_456_789)),
            ("9223372036854775807.0", Whole(i64::MAX)),
            ("9223372036854775807e0", Whole(most)),
            ("9223372036854775807.", Whole(most)),
            (
                "9223372036854775807.000000000000000000000000000000",
                Whole(most),
            ),
            ("92233720368547758070000e-4", Whole(most)),
            ("9223372036854775806.5", Whole(i64::MAX - 1)),
            ("-9223372036854775807.0", Whole(-i64::MAX)),
            // At an end of 64 bits, and not written as that number and zeros.
            ("9223372036854775807.5", End(most)),
            ("-9223372036854775808.5", End(least)),
            ("-92233720368547758085e-1", End(least)),
            ("-92233720368547758080e-1", Nearest),
            (
                "9223372036854775807.0000000000000000000000000000001",
                End(most),
            ),
            (
                "92233720368547758070000000000000000000000001e-25",
                End(most),
            ),
            // The double has a fraction, or is what the digits write.
            ("4.5", Nearest),
            (".5", Nearest),
            ("-0.5", Nearest),
            ("1e-400", Nearest),
            ("9007199254740991.0", Nearest),
            ("9007199254740991e0", Nearest),
            ("9007199254740992.5", Nearest),
            ("1e3", Nearest),
            ("1.0E+2", Nearest),
            ("5.0", Nearest),
            ("5.", Nearest),
            ("+5.0", Nearest),
            ("-5.0", Nearest),
            ("0.0", Nearest),
            ("-0.0", Nearest),
            ("0e999", Nearest),
            ("0e99999999999999999999999999", Nearest),
            ("-9223372036854775808.0", Nearest),
            ("-9223372036854775808e0", Nearest),
            // Below 2^52 a double may have a fraction.
            ("4503599627370495.5", Nearest),
            ("-4503599627370495.5", Nearest),
            // No fraction and no exponent, past every whole number, or no number.
            ("9007199254740993", Nearest),
            ("9223372036854775807", Nearest),
            ("-9223372036854775808", Nearest),
            ("9223372036854775808", Nearest),
            ("9223372036854775808.0", Nearest),
            ("-9223372036854775809.5", Nearest),
            ("1e400", Nearest),
            ("1.5e300", Nearest),
            ("NaN", Nearest),
            ("Infinity", Nearest),
            ("9007199254740993.0x", Nearest),
            ("a", Nearest),
            ("", Nearest),
        ];
        for (text, is) in cases {
            assert_eq!(cut(text), is, "{text}");
        }
        // Underflow: the double is zero, so it has no fraction, and so are the digits
        // cut.
        for text in ["1e-99999999999999999999999999", "-1e-400"] {
            assert_eq!(cut(text), Nearest, "{text}");
        }
    }

    #[test]
    fn what_begins_as_no_number() {
        for text in ["a", "é1", "nan", "infinity", "NaNa"] {
            assert!(is_no_number(text), "{text}");
        }
        for text in ["7d", ".5", "-a", "NaN", "Infinity", ""] {
            assert!(!is_no_number(text), "{text}");
        }
    }

    #[test]
    fn versions() {
        for text in ["1.2", "1.2.3", "10.0"] {
            assert!(in_versions(text), "{text}");
        }
        for text in ["1", ".1", "1.", "1..2", "1.a", "1.2-3", ".", ""] {
            assert!(!in_versions(text), "{text}");
        }
    }
}
