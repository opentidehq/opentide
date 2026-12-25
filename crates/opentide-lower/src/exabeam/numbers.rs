//! What a value of a query is as a number, an address or an instant, and the ends
//! of a range.
//!
//! What is proved: each function gives what `meaning` calls by the same name, for
//! every text. Whether a text is an address is the standard library's to say.

use opentide_exabeam::check::parse_ip;
use opentide_mir::{Value as Read, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, two_to};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use super::column::Holds;
#[cfg(verus_keep_ghost)]
use super::glyphs::text_in;
use super::glyphs::{Scalar, characters, is, lower, part, same, string};
#[cfg(verus_keep_ghost)]
use super::meaning;
use crate::datadog::number::Num;
use crate::words::As;

/// What a value is compared with.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub enum Bound {
    /// A number.
    Number(Num),
    /// An instant, in nanoseconds since 1970.
    Time(i64),
    /// A text, which is read as a type first.
    Text(String),
    /// The value of the `FOREACH`.
    Given,
}

/// An end of a range.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub enum End {
    /// `*`: none.
    Open,
    /// A value, and what both sides are read as.
    At(As, Bound),
}

verus! {

impl Bound {
    /// Its value, `given` being that of the `FOREACH`.
    pub open spec fn means(self, given: Value) -> Value {
        match self {
            Self::Number(n) => n.means(),
            Self::Time(n) => Value::Time(n as int),
            Self::Text(s) => Value::Str(s@),
            Self::Given => given,
        }
    }
}

impl End {
    /// It as the meaning has it.
    pub open spec fn means(self) -> meaning::End {
        match self {
            Self::Open => meaning::End::Open,
            Self::At(to, bound) => meaning::End::At(to, bound.means(Value::Missing)),
        }
    }

    /// Whether it needs no `FOREACH`.
    pub open spec fn known(self) -> bool {
        self matches Self::At(_, bound) ==> !(bound is Given)
    }
}

} // verus!

/// Whether a double is a number, and no infinity.
#[verus_spec(r => ensures r == is_finite(bits))]
fn finite(bits: u64) -> bool {
    let r = bits / 0x10_0000_0000_0000 % 2048 != 2047;
    proof! {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    }
    r
}

/// The double of some bits.
// unproved(library): the standard library's own
#[verus_verify(external_body)]
#[verus_spec(r => ensures r.to_bits_spec() == bits)]
fn double(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// The number a text writes.
#[verus_spec(r =>
    ensures
        match r { Some(n) => meaning::number_of(of@) == Some(n.means()), None => meaning::number_of(of@) is None },
)]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "the prover has no contract for a number made of a bool"
)]
pub fn number(of: &str) -> Option<Num> {
    let all = characters(of);
    let signed = !all.is_empty() && (all[0] == '-' || all[0] == '+');
    let from: usize = if signed { 1 } else { 0 };
    proof_decl! { let ghost digits = if signed { of@.skip(1) } else { of@ }; }
    proof! { assert(digits =~= of@.skip(from as int)); }
    if from >= all.len() || !all[from].is_ascii_digit() {
        return None;
    }
    proof! { assert(digits[0] == all@[from as int]); }
    match read_number(of)? {
        Read::Int(n) => Some(Num::Int(n)),
        Read::Real(bits) if finite(bits) => Some(Num::Real(double(bits))),
        _ => None,
    }
}

/// Whether a text is an address of IPv4.
// unproved(library): the standard library reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::is_ipv4(of@))]
pub fn is_ipv4(of: &str) -> bool {
    parse_ip(of).is_some_and(|address| address.is_ipv4())
}

/// Whether it is one of IPv6.
// unproved(library): the standard library reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::is_ipv6(of@))]
pub fn is_ipv6(of: &str) -> bool {
    parse_ip(of).is_some_and(|address| address.is_ipv6())
}

/// What a network's address is before its `/`.
#[verus_spec(r => ensures text_in(r) == meaning::before_slash(of@))]
pub fn before_slash(of: &str) -> Option<String> {
    let all = characters(of);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            meaning::before_slash(of@) == match meaning::before_slash(of@.skip(i as int)) {
                Some(rest) => Some(out@ + rest),
                None => None,
            },
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost (before, rest) = (out@, of@.skip(i as int)); }
        proof! { assert(rest.skip(1) =~= of@.skip(i + 1)); }
        if all[i] == '/' {
            proof! { assert(before + Seq::<char>::empty() =~= before); }
            return Some(out);
        }
        out.push(all[i]);
        proof! {
            match meaning::before_slash(rest.skip(1)) {
                Some(more) => assert(before + (seq![rest[0]] + more) =~= out@ + more),
                None => {},
            }
        }
        i += 1;
    }
    None
}

/// Whether the characters from here to there are as a shape says: `0` is any
/// digit, and a letter any case of it.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r == meaning::shaped(of@.subrange(from as int, to as int), shape@),
)]
fn shaped(of: &[char], from: usize, to: usize, shape: &str) -> bool {
    let cut = string(&part(of, from, to));
    let (low, marks) = (characters(&lower(&cut)), characters(&lower(shape)));
    let (own, want) = (characters(&cut), characters(shape));
    if own.len() != want.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            own@ == of@.subrange(from as int, to as int),
            want@ == shape@,
            own@.len() == want@.len(),
            low@ == meaning::lower(own@),
            marks@ == meaning::lower(want@),
            i <= own@.len(),
            forall|k: int| 0 <= k < i ==> if want@[k] == '0' {
                '0' <= #[trigger] own@[k] <= '9'
            } else {
                meaning::lower(own@)[k] == meaning::lower(want@)[k]
            },
        decreases own@.len() - i
    ))]
    while i < own.len() {
        let fits = if want[i] == '0' {
            own[i].is_ascii_digit()
        } else {
            low[i] == marks[i]
        };
        if !fits {
            proof! {
                // Names the character, so that the shape is asked of it.
                if meaning::shaped(own@, want@) {
                    let at = own@[i as int];
                    assert(false);
                }
            }
            return false;
        }
        i += 1;
    }
    true
}

/// How many digits there are from here on.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r == meaning::digits(of@.skip(from as int)),
        r <= of@.len() - from,
)]
fn digits(of: &[char], from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            meaning::digits(of@.skip(from as int)) == (i - from) + meaning::digits(of@.skip(i as int)),
        decreases of@.len() - i
    ))]
    while i < of.len() && of[i].is_ascii_digit() {
        proof! { assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1)); }
        i += 1;
    }
    i - from
}

/// A time with its zone, or in UTC where it is written without one.
#[verus_spec(r => ensures text_in(r) == meaning::zoned(of@))]
pub fn zoned(of: &str) -> Option<String> {
    let all = characters(of);
    proof! {
        reveal_strlit("0000-00-00T00:00:00");
        reveal_strlit("Z");
    }
    if all.len() < 19 || !shaped(&all, 0, 19, "0000-00-00T00:00:00") {
        proof! { assert(of@.len() >= 19 ==> of@.subrange(0, 19) =~= of@.take(19)); }
        return None;
    }
    proof! { assert(of@.subrange(0, 19) =~= of@.take(19)); }
    let fraction = if all.len() > 19 && all[19] == '.' {
        digits(&all, 20)
    } else {
        0
    };
    let zone: usize = if fraction > 0 { 20 + fraction } else { 19 };
    proof_decl! {
        let ghost rest = of@.skip(19);
        let ghost after = if fraction > 0 { rest.skip(1 + fraction as int) } else { rest };
    }
    proof! {
        if rest.len() > 0 {
            assert(rest.skip(1) =~= of@.skip(20));
        }
        assert(after =~= of@.skip(zone as int));
    }
    if zone == all.len() {
        let mut out = string(&all);
        out.push('Z');
        proof! { assert(out@ =~= of@ + "Z"@); }
        return Some(out);
    }
    let z = string(&part(&all, zone, all.len()));
    proof! {
        assert(z@ =~= after);
        assert(after.skip(1) =~= of@.subrange(zone + 1, of@.len() as int));
    }
    if is(&z, "z")
        || ((all[zone] == '+' || all[zone] == '-') && shaped(&all, zone + 1, all.len(), "00:00"))
    {
        Some(string(&all))
    } else {
        None
    }
}

/// An end of a range of a field that holds these.
#[verus_spec(r =>
    requires
        of.reads(),
    ensures
        r matches Some(end) ==> end.known(),
        forall|named: meaning::Named| #![trigger meaning::end_of(named, of.token@)] named.holds == holds ==> meaning::end_of(named, of.token@) == match r { Some(end) => Some(end.means()), None => None },
)]
pub fn end(holds: Holds, of: &Scalar) -> Option<End> {
    if same(&of.text, "*") {
        return Some(End::Open);
    }
    if let Some(n) = number(&of.text) {
        if !matches!(holds, Holds::Time) {
            return Some(End::At(As::Number, Bound::Number(n)));
        }
        // Fewer digits would be a day of 1970, or a number of seconds.
        return match n {
            Num::Int(ms) if characters(&of.text).len() >= 10 => {
                let at = ms.checked_mul(1_000_000)?;
                Some(End::At(As::Time, Bound::Time(at)))
            }
            _ => None,
        };
    }
    if is_ipv4(&of.text) {
        Some(End::At(As::Ip, Bound::Text(of.text.clone())))
    } else {
        let time = zoned(&of.text)?;
        Some(End::At(As::Time, Bound::Text(time)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn whole(of: &str) -> Option<i64> {
        match number(of)? {
            Num::Int(n) => Some(n),
            Num::Real(_) => None,
        }
    }

    #[test]
    fn a_number_has_a_digit_first_or_behind_a_sign() {
        assert_eq!(whole("12"), Some(12));
        assert_eq!(whole("-12"), Some(-12));
        assert_eq!(whole("+12"), Some(12));
        assert!(matches!(number("1.5"), Some(Num::Real(_))));
        for of in ["", "-", ".5", "inf", "nan", "1e999", "1a", "--1", " 1"] {
            assert!(number(of).is_none(), "{of}");
        }
    }

    #[test]
    fn a_time_without_a_zone_is_in_utc() {
        for (of, zone) in [
            ("2026-01-02T03:04:05", Some("2026-01-02T03:04:05Z")),
            ("2026-01-02t03:04:05.123", Some("2026-01-02t03:04:05.123Z")),
            ("2026-01-02T03:04:05z", Some("2026-01-02T03:04:05z")),
            (
                "2026-01-02T03:04:05.1+02:00",
                Some("2026-01-02T03:04:05.1+02:00"),
            ),
            (
                "2026-01-02T03:04:05-02:00",
                Some("2026-01-02T03:04:05-02:00"),
            ),
            ("2026-01-02T03:04:05.", None),
            ("2026-01-02T03:04:05+0200", None),
            ("2026-01-02T03:04", None),
            ("2026-01-02 03:04:05", None),
        ] {
            assert_eq!(zoned(of).as_deref(), zone, "{of}");
        }
    }

    #[test]
    fn a_network_has_its_address_before_the_slash() {
        assert_eq!(before_slash("10.0.0.0/8").as_deref(), Some("10.0.0.0"));
        assert_eq!(before_slash("/").as_deref(), Some(""));
        assert_eq!(before_slash("10.0.0.0"), None);
    }

    #[test]
    fn an_end_of_a_range_is_a_number_an_address_or_an_instant() {
        let at = |holds, token| end(holds, &Scalar::read(token));
        assert!(matches!(at(Holds::Number, "*"), Some(End::Open)));
        assert!(matches!(
            at(Holds::Number, "5"),
            Some(End::At(As::Number, Bound::Number(Num::Int(5))))
        ));
        assert!(matches!(
            at(Holds::Time, "1700000000000"),
            Some(End::At(As::Time, Bound::Time(1_700_000_000_000_000_000)))
        ));
        for token in ["170000000", "1700000000000.5", "99999999999999", "x"] {
            assert!(at(Holds::Time, token).is_none(), "{token}");
        }
        assert!(matches!(
            at(Holds::Address, "10.0.0.1"),
            Some(End::At(As::Ip, Bound::Text(of))) if of == "10.0.0.1"
        ));
        assert!(matches!(
            at(Holds::Time, "'2026-01-02T03:04:05'"),
            Some(End::At(As::Time, Bound::Text(of))) if of == "2026-01-02T03:04:05Z"
        ));
    }
}
