//! Numbers and versions in the texts of a query.

use opentide_mir::spelled::{characters, digits, part};
use opentide_mir::{Value as Read, read_number};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, ten_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, is_exponent, is_number, leading, read_number as formal_read, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, two_to};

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
// unproved(library): the standard library's own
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
    if s.len() - point < 2 || !zeros(s.as_slice(), point + 1) {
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
fn zeros(s: &[char], from: usize) -> bool {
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
    if read_number(text).is_none() {
        return false;
    }
    let s = characters(text);
    let s = s.as_slice();
    let (all, many, at) = mantissa(s);
    let power = exponent(s, at);
    let most: u64 = if s[0] == '-' {
        0x8000_0000_0000_0000
    } else {
        0x7fff_ffff_ffff_ffff
    };
    // Where the point stands, counted from the first digit.
    let point = all.len() as i128 - many as i128 + power;
    proof! {
        let v = digits_value(all@);
        let exact = decimal_parts(s@).2;
        lemma_nineteen_places();
        lemma_digits_bound(all@);
        if exact > u64::MAX && power == u64::MAX + 1 {
            lemma_far_up(v, exact - many, most as nat);
            lemma_far_up(v, power - many, most as nat);
        } else if exact < -u64::MAX && power == -(u64::MAX + 1) {
            lemma_far_down(v, all@.len(), exact - many, most as nat);
            lemma_far_down(v, all@.len(), power - many, most as nat);
        }
    }
    passes(all.as_slice(), point, most)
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
    let from: usize = if !s.is_empty() && (s[0] == '+' || s[0] == '-') {
        1
    } else {
        0
    };
    proof! { assert(unsigned(s@) =~= s@.skip(from as int)); }
    let end = digits(s, from);
    let mut all = Vec::new();
    push_part(&mut all, s, from, end);
    let mut at = end;
    let mut many: usize = 0;
    if end < s.len() && s[end] == '.' {
        at = digits(s, end + 1);
        many = at - (end + 1);
        push_part(&mut all, s, end + 1, at);
    }
    proof! {
        lemma_parts(s@, from as int, end as int, at as int);
        assert(all@ =~= decimal_parts(s@).0);
    }
    (all, many, at)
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
/// from the first of them, is past the most.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> '0' <= #[trigger] all@[i] <= '9',
        -0x1_0000_0000_0000_0000_0000 <= point <= 0x1_0000_0000_0000_0000_0000,
        1_000_000_000_000_000_000 <= most < 10_000_000_000_000_000_000,
    ensures
        r == past(digits_value(all@), point - all@.len(), most as nat),
)]
fn passes(all: &[char], point: i128, most: u64) -> bool {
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
    proof_decl! { let ghost rest = all@.skip(at as int); }
    proof! {
        lemma_nineteen_places();
        lemma_zeros(all@.take(at as int));
        lemma_joined(all@.take(at as int), rest);
        assert(all@.take(at as int) + rest =~= all@);
        assert(digits_value(all@) == digits_value(rest));
    }
    if at == all.len() {
        proof! {
            let shift = point - all@.len();
            if shift >= 0 {
                let p = ten_to(shift as nat);
                assert(0 * p == 0) by (nonlinear_arith);
            }
        }
        return false;
    }
    let places = point - at as i128;
    proof! { lemma_places(rest, point - all@.len(), most as nat); }
    if places != 19 {
        return places > 19;
    }
    let head = first_nineteen(all, at);
    proof! { lemma_at_nineteen(rest, most as nat); }
    if head != most {
        return head > most;
    }
    if all.len() - at <= 19 {
        return false;
    }
    let none = zeros(all, at + 19);
    proof! {
        if !none {
            let i = choose|i: int| at + 19 <= i < all@.len() && all@[i] != '0';
            assert(rest[i - at] != '0');
        } else {
            assert forall|i: int| 19 <= i < rest.len() implies #[trigger] rest[i] == '0' by {
                assert(all@[i + at] == '0');
            }
        }
    }
    !none
}

/// The number that the first nineteen digits from a place write, with zeros for
/// those that are not there.
#[verus_spec(r =>
    requires
        at <= all@.len(),
        forall|i: int| 0 <= i < all@.len() ==> '0' <= #[trigger] all@[i] <= '9',
    ensures
        r == digits_value(nineteen(all@.skip(at as int))),
)]
fn first_nineteen(all: &[char], at: usize) -> u64 {
    let mut head: u64 = 0;
    let mut k: usize = 0;
    proof_decl! { let ghost padded = nineteen(all@.skip(at as int)); }
    proof! { lemma_nineteen_places(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            forall|i: int| 0 <= i < all@.len() ==> '0' <= #[trigger] all@[i] <= '9',
            padded == nineteen(all@.skip(at as int)),
            k <= 19,
            head == digits_value(padded.take(k as int)),
            head < ten_to(k as nat),
            ten_to(19) == 10_000_000_000_000_000_000,
        decreases 19 - k,
    ))]
    while k < 19 {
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
    proof! { assert(padded.take(19) =~= padded); }
    head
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
pub closed spec fn number_in(text: Text) -> Option<Value> {
    match formal_read(text) {
        Some(Value::Real(bits)) if !is_finite(bits) => None,
        of => of,
    }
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
    if point + 1 < text.len() && forall|i: int| point < i < text.len() ==> #[trigger] text[i] == '0' {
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
/// double nearest to it: measured, `9223372036854775807.5` is "out of range".
pub closed spec fn past_all(text: Text) -> bool {
    is_number(text) && {
        let (digits, many, power) = decimal_parts(text);
        let most: int = if text[0] == '-' {
            0x8000_0000_0000_0000
        } else {
            0x7fff_ffff_ffff_ffff
        };
        let shift = power - many;
        if shift >= 0 {
            digits_value(digits) * ten_to(shift as nat) > most
        } else {
            digits_value(digits) > most * ten_to((-shift) as nat)
        }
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

/// Whether a value, moved by so many places, is past the most.
spec fn past(value: nat, places: int, most: nat) -> bool {
    if places >= 0 {
        value * ten_to(places as nat) > most
    } else {
        value > most * ten_to((-places) as nat)
    }
}

/// The first nineteen digits of some, with zeros for those that are not there.
spec fn nineteen(digits: Text) -> Text {
    Seq::new(19, |i: int| if i < digits.len() { digits[i] } else { '0' })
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
proof fn lemma_far_up(value: nat, places: int, most: nat)
    requires
        places >= 19,
        most < ten_to(19),
    ensures
        past(value, places, most) == (value > 0),
{
    lemma_grows(19, places as nat);
    let p = ten_to(places as nat);
    assert(value > 0 ==> value * p >= p) by (nonlinear_arith);
    assert(value == 0 ==> value * p == 0) by (nonlinear_arith);
}

/// Moved back past all its digits, a value is not past.
proof fn lemma_far_down(value: nat, long: nat, places: int, most: nat)
    requires
        value < ten_to(long),
        -places >= long,
        places < 0,
        most >= 1,
    ensures
        !past(value, places, most),
{
    lemma_grows(long, (-places) as nat);
    let p = ten_to((-places) as nat);
    assert(most * p >= p) by (nonlinear_arith)
        requires
            most >= 1,
    ;
}

/// Where the point stands after fewer than nineteen digits the number is not
/// past, and after more it is.
proof fn lemma_places(digits: Text, places: int, most: nat)
    requires
        digits.len() > 0,
        digits[0] != '0',
        forall|i: int| 0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9',
        ten_to(18) <= most < ten_to(19),
    ensures
        digits.len() + places < 19 ==> !past(digits_value(digits), places, most),
        digits.len() + places > 19 ==> past(digits_value(digits), places, most),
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
            assert(value * p <= top * p) by (nonlinear_arith)
                requires
                    value < top,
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
            assert(most * p >= low * p) by (nonlinear_arith)
                requires
                    most >= low,
            ;
        } else if point > 19 {
            lemma_times(19, back);
            lemma_grows(19 + back, (long - 1) as nat);
            let top = ten_to(19);
            assert(most * p < top * p) by (nonlinear_arith)
                requires
                    most < top,
                    p >= 1,
            ;
        }
    }
}

/// With the point after the nineteenth place, those nineteen decide, and at the
/// most itself whether a later digit is not 0.
proof fn lemma_at_nineteen(digits: Text, most: nat)
    requires
        digits.len() > 0,
        forall|i: int| 0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9',
    ensures
        ({
            let head = digits_value(nineteen(digits));
            let later = exists|i: int| 19 <= i < digits.len() && #[trigger] digits[i] != '0';
            past(digits_value(digits), 19 - digits.len(), most) == (head > most || (head == most
                && later))
        }),
{
    let head = digits_value(nineteen(digits));
    let long = digits.len();
    if long <= 19 {
        let fill = Seq::new((19 - long) as nat, |i: int| '0');
        assert(digits + fill =~= nineteen(digits));
        lemma_joined(digits, fill);
        lemma_zeros(fill);
    } else {
        let (front, tail) = (digits.take(19), digits.skip(19));
        assert(front =~= nineteen(digits));
        assert(front + tail =~= digits);
        lemma_joined(front, tail);
        lemma_digits_bound(tail);
        let (rest, p) = (digits_value(tail), ten_to(tail.len()));
        assert(head > most ==> head * p >= most * p + p) by (nonlinear_arith);
        assert(head < most ==> head * p + p <= most * p) by (nonlinear_arith);
        if exists|i: int| 19 <= i < long && #[trigger] digits[i] != '0' {
            let i = choose|i: int| 19 <= i < long && #[trigger] digits[i] != '0';
            lemma_some(tail, i - 19);
        } else {
            assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == '0' by {
                assert(digits[i + 19] == '0');
            }
            lemma_zeros(tail);
        }
    }
}

/// Digits with one that is not 0 write more than 0.
proof fn lemma_some(s: Text, at: int)
    requires
        0 <= at < s.len(),
        s[at] != '0',
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
    ensures
        digits_value(s) > 0,
{
    let (front, tail) = (s.take(at), s.skip(at));
    assert(front + tail =~= s);
    lemma_joined(front, tail);
    assert forall|i: int| 0 <= i < tail.len() implies '0' <= #[trigger] tail[i] <= '9' by {
        assert(tail[i] == s[at + i]);
    }
    assert(tail[0] == s[at]);
    lemma_least(tail);
    lemma_grows(0, (tail.len() - 1) as nat);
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
            "+9223372036854775808",
            "9223372036854775807.5",
            "9223372036854775807.0000000001",
            "-9223372036854775808.5",
            "-9223372036854775809",
            "92233720368547758070001e-4",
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
