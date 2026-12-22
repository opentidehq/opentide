//! The yara-l-1.0 facts the checks share: section order and profiles,
//! Google's limits, durations, near-miss suggestions and RE2 patterns. None of
//! it reads a tree.

use crate::Profile;
use opentide_core::re2::{self, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_spec::{decimal, digit_value, is_digit};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Section order of yara-l-1.0 "Sections"; `select` and `unselect` share 12.
pub(crate) fn section_rank(name: &str) -> u8 {
    match name {
        "meta" => 1,
        "setup" => 2,
        "events" => 3,
        "match" => 4,
        "outcome" => 5,
        "condition" => 6,
        "options" => 7,
        "export" => 8,
        "dedup" => 9,
        "order" => 10,
        "limit" => 11,
        _ => 12,
    }
}

pub(crate) fn in_profile(name: &str, profile: Profile) -> bool {
    match profile {
        Profile::Rule => matches!(
            name,
            "meta" | "setup" | "events" | "match" | "outcome" | "condition" | "options" | "export"
        ),
        // `meta` is optional in a search and ignored (getting-started).
        Profile::Search => !matches!(name, "setup" | "options"),
    }
}

/// The most `in` statements of each kind (total, regex, cidr).
pub(crate) fn reference_limits(profile: Profile) -> (usize, usize, usize) {
    match profile {
        Profile::Rule => (10, 5, 5),
        Profile::Search => (7, 4, 2),
    }
}

pub(crate) const MAX_OUTCOMES: usize = 20;

/// A search's grouped fields: aliases for groups of UDM fields
/// (search-syntax-reference, "Search grouped fields").
pub(crate) const GROUPED_FIELDS: &[&str] = &[
    "domain",
    "email",
    "file_path",
    "hash",
    "hostname",
    "ip",
    "namespace",
    "process_id",
    "user",
];
/// Minutes in a day.
#[verus_verify]
pub(crate) const DAY: u64 = 24 * 60;

/// The leading run of ASCII digits of `b`: where it ends, and its value
/// saturated at `u128::MAX`.
#[verus_spec(r =>
    ensures
        r.0 == digit_run(b@),
        r.0 <= b@.len(),
        forall|j: int| 0 <= j < r.0 ==> is_digit(#[trigger] b@[j]),
        r.1 == saturate_wide(decimal(b@.take(r.0 as int))),
)]
fn leading_digits(b: &[u8]) -> (usize, u128) {
    let mut i: usize = 0;
    let mut value: u128 = 0;
    proof! {
        assert(b@.take(0) =~= Seq::<u8>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b@.len(),
            forall|j: int| 0 <= j < i ==> is_digit(#[trigger] b@[j]),
            value == saturate_wide(decimal(b@.take(i as int))),
        decreases b@.len() - i,
    ))]
    while i < b.len() && b[i] >= b'0' && b[i] <= b'9' {
        let k = b[i] - b'0';
        proof! {
            assert(b@.take(i + 1) =~= b@.take(i as int).push(b@[i as int]));
            opentide_spec::lemma_decimal_push(b@.take(i as int), b@[i as int]);
            lemma_wide_step(decimal(b@.take(i as int)), k as nat);
        }
        value = value.saturating_mul(10).saturating_add(u128::from(k));
        i += 1;
    }
    proof! {
        lemma_digit_run(b@, i as int);
    }
    (i, value)
}

/// `value`, or `u64::MAX` when it does not fit.
#[expect(
    clippy::cast_possible_truncation,
    reason = "the value fits: it is at most u64::MAX"
)]
#[verus_spec(r => ensures r == saturate(value as nat))]
fn narrow(value: u128) -> u64 {
    if value > u128::from(u64::MAX) {
        u64::MAX
    } else {
        value as u64
    }
}

/// An integer literal's value (`INTEGER` is a run of ASCII digits). One too
/// large for `u64` is `u64::MAX`, past every limit, as a duration's minutes
/// saturate: it read as no number, and a caller's default then passed it
/// (#2601). `None` for any other text.
///
/// Proved (#2642): `integer_of`, the digits' exact value saturated.
#[verus_spec(r => ensures r == integer_of(text.spec_bytes()))]
pub(crate) fn integer(text: &str) -> Option<u64> {
    let b = text.as_bytes();
    let (d, value) = leading_digits(b);
    if d == 0 || d < b.len() {
        return None;
    }
    proof! {
        assert(b@.take(d as int) =~= b@);
    }
    Some(narrow(value))
}

/// A duration's whole minutes, and its unit. Minutes too many for `u64` are
/// `u64::MAX`, past every limit, as an integer literal's value saturates: an
/// amount too large for `u64` read as no duration (#2642).
///
/// Proved (#2642): the minutes of `duration_of`, the exact product
/// saturated (never a fallback), and the unit the text after the digits.
#[verus_spec(r =>
    ensures
        r is Some <==> duration_of(text.spec_bytes()) is Some,
        r matches Some((minutes, unit)) ==> duration_of(text.spec_bytes()) == Some(minutes)
            && unit.spec_bytes() == text.spec_bytes().skip(digit_run(text.spec_bytes()) as int),
)]
pub(crate) fn duration(text: &str) -> Option<(u64, &str)> {
    let b = text.as_bytes();
    // ASCII digits: as many bytes as characters.
    let (digits, amount) = leading_digits(b);
    if digits == 0 {
        return None;
    }
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        lemma_ascii_boundary(b@, digits as int);
    }
    let (_, unit) = text.split_at(digits);
    let u = unit.as_bytes();
    proof! {
        assert(u@ == b@.skip(digits as int));
    }
    let seconds: u128 = if u.len() == 1 && u[0] == b's' {
        proof! {
            assert(u@ =~= seq![115u8]);
        }
        1
    } else if u.len() == 1 && u[0] == b'm' {
        proof! {
            assert(u@ =~= seq![109u8]);
        }
        60
    } else if u.len() == 1 && u[0] == b'h' {
        proof! {
            assert(u@ =~= seq![104u8]);
        }
        60 * 60
    } else if u.len() == 1 && u[0] == b'd' {
        proof! {
            assert(u@ =~= seq![100u8]);
        }
        60 * u128::from(DAY)
    } else if u.len() == 1 && u[0] == b'w' {
        proof! {
            assert(u@ =~= seq![119u8]);
        }
        7 * 60 * u128::from(DAY)
    } else if u.len() == 2 && u[0] == b'm' && u[1] == b'o' {
        proof! {
            assert(u@ =~= seq![109u8, 111u8]);
        }
        30 * 60 * u128::from(DAY)
    } else {
        proof! {
            assert(unit_seconds(u@) is None);
        }
        return Some((0, unit));
    };
    proof! {
        lemma_minutes(decimal(b@.take(digits as int)), seconds as nat);
    }
    Some((narrow(amount.saturating_mul(seconds) / 60), unit))
}

/// Appends `n` in decimal digits.
#[verus_spec(
    ensures
        vstd::utf8::encode_utf8(final(out)@) == vstd::utf8::encode_utf8(old(out)@)
            + decimal_bytes(n as nat),
    decreases n,
)]
fn push_decimal(out: &mut String, n: u64) {
    if n >= 10 {
        push_decimal(out, n / 10);
    }
    let byte = b'0' + (n % 10) as u8;
    let digit = byte as char;
    proof_decl! { let ghost before = out@; }
    out.push(digit);
    proof! {
        vstd::utf8::encode_utf8_push(before, digit);
        assert(digit as u32 == byte as u32);
        lemma_ascii_scalar(digit, byte);
        if n < 10 {
            assert(n % 10 == n);
        }
    };
}

/// `minutes` as the shortest duration text: whole weeks of days in days
/// (`14d`), whole hours in hours (`72h`), else minutes (`90m`).
///
/// Proved (#2642): read back through `duration` (`duration_of`), the text
/// is `minutes` exactly.
#[verus_spec(r => ensures duration_of(vstd::utf8::encode_utf8(r@)) == Some(minutes))]
pub(crate) fn format_minutes(minutes: u64) -> String {
    let (amount, byte) = if minutes.is_multiple_of(DAY) && minutes >= 7 * DAY {
        (minutes / DAY, b'd')
    } else if minutes.is_multiple_of(60) {
        (minutes / 60, b'h')
    } else {
        (minutes, b'm')
    };
    let unit = byte as char;
    let mut out = String::new();
    push_decimal(&mut out, amount);
    proof_decl! { let ghost digits = out@; }
    out.push(unit);
    proof! {
        let ds = decimal_bytes(amount as nat);
        let u = byte;
        let seconds: nat = if u == 100u8 {
            86400
        } else if u == 104u8 {
            3600
        } else {
            60
        };
        vstd::utf8::encode_utf8_push(digits, unit);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(unit as u32 == byte as u32);
        lemma_ascii_scalar(unit, byte);
        let s = ds.push(u);
        assert(vstd::utf8::encode_utf8(out@) =~= s);
        lemma_decimal_bytes(amount as nat);
        assert forall|j: int| 0 <= j < ds.len() implies is_digit(#[trigger] s[j]) by {
            assert(s[j] == ds[j]);
        }
        assert(s[ds.len() as int] == u);
        lemma_digit_run(s, ds.len() as int);
        assert(s.take(ds.len() as int) =~= ds);
        assert(s.skip(ds.len() as int) =~= seq![u]);
        assert(amount as nat * seconds / 60 == minutes as nat) by (nonlinear_arith)
            requires
                seconds == 86400 ==> amount * 1440 == minutes,
                seconds == 3600 ==> amount * 60 == minutes,
                seconds == 60 ==> amount == minutes,
                seconds == 86400 || seconds == 3600 || seconds == 60,
        ;
    }
    out
}

/// A window of `count` units of `per` minutes each (`by 2 week`): the
/// count's value, or 1 when the window names no count (`by day`), times
/// `per`, saturated; `None` when the count is not an integer literal.
///
/// Proved (#2642): the exact product saturated at `u64::MAX`; no fallback.
#[expect(
    clippy::manual_map,
    reason = "the proof follows the `match`, not `map` (no closure contracts)"
)]
#[verus_spec(r =>
    ensures
        count is None ==> r == Some(per),
        count matches Some(t) ==> r == (match integer_of(t.spec_bytes()) {
            Some(_) => Some(saturate(decimal(t.spec_bytes()) * per as nat)),
            None => None,
        }),
)]
pub(crate) fn unit_window(count: Option<&str>, per: u64) -> Option<u64> {
    match count {
        None => Some(per),
        Some(text) => match integer(text) {
            Some(n) => {
                proof! {
                    lemma_count_times(decimal(text.spec_bytes()), per as nat);
                }
                Some(n.saturating_mul(per))
            }
            None => None,
        },
    }
}

/// Whether `#e <op> number` bounds event `e` (it is not met by zero events);
/// `None` when `number` is not an integer literal.
///
/// Proved (#2642): `bounds` of the literal's exact value; no fallback to 0.
#[verus_spec(r =>
    ensures
        r is Some <==> integer_of(number.spec_bytes()) is Some,
        r matches Some(b) ==> b == bounds(op.spec_bytes(), decimal(number.spec_bytes())),
)]
pub(crate) fn count_bounds(op: &str, number: &str) -> Option<bool> {
    let n = integer(number)?;
    let o = op.as_bytes();
    let gt = o.len() == 1 && o[0] == b'>';
    let ge = o.len() == 2 && o[0] == b'>' && o[1] == b'=';
    let eq = o.len() == 1 && o[0] == b'=';
    let ne = o.len() == 2 && o[0] == b'!' && o[1] == b'=';
    proof! {
        assert(gt == (o@ == seq![62u8])) by {
            if o@ == seq![62u8] {
                assert(o@[0] == 62u8);
            }
            if gt {
                assert(o@ =~= seq![62u8]);
            }
        }
        assert(ge == (o@ == seq![62u8, 61u8])) by {
            if o@ == seq![62u8, 61u8] {
                assert(o@[0] == 62u8 && o@[1] == 61u8);
            }
            if ge {
                assert(o@ =~= seq![62u8, 61u8]);
            }
        }
        assert(eq == (o@ == seq![61u8])) by {
            if o@ == seq![61u8] {
                assert(o@[0] == 61u8);
            }
            if eq {
                assert(o@ =~= seq![61u8]);
            }
        }
        assert(ne == (o@ == seq![33u8, 61u8])) by {
            if o@ == seq![33u8, 61u8] {
                assert(o@[0] == 33u8 && o@[1] == 61u8);
            }
            if ne {
                assert(o@ =~= seq![33u8, 61u8]);
            }
        }
        // Saturation keeps zero and every value above it apart.
        assert((n > 0) == (decimal(number.spec_bytes()) > 0));
    }
    Some(gt || (ge && n > 0) || (eq && n > 0) || (ne && n == 0))
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// How many of `s`'s first bytes are ASCII digits.
pub(crate) open spec fn digit_run(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 || !is_digit(s[0]) {
        0
    } else {
        1 + digit_run(s.drop_first())
    }
}

/// `n`, or `u64::MAX` when it does not fit: a value that saturates.
pub(crate) open spec fn saturate(n: nat) -> u64 {
    if n <= u64::MAX {
        n as u64
    } else {
        u64::MAX
    }
}

/// `n`, or `u128::MAX` when it does not fit.
spec fn saturate_wide(n: nat) -> u128 {
    if n <= u128::MAX {
        n as u128
    } else {
        u128::MAX
    }
}

/// An integer literal's value: `None` unless `s` is one or more ASCII
/// digits, and then their value saturated at `u64::MAX`.
pub(crate) open spec fn integer_of(s: Seq<u8>) -> Option<u64> {
    if s.len() > 0 && digit_run(s) == s.len() {
        Some(saturate(decimal(s)))
    } else {
        None
    }
}

/// The seconds in one of `unit`: `s`, `m`, `h`, `d`, `w` or `mo`; `None` for
/// any other unit.
pub(crate) open spec fn unit_seconds(unit: Seq<u8>) -> Option<nat> {
    if unit == seq![115u8] {
        Some(1)
    } else if unit == seq![109u8] {
        Some(60)
    } else if unit == seq![104u8] {
        Some(3600)
    } else if unit == seq![100u8] {
        Some(86400)
    } else if unit == seq![119u8] {
        Some(7 * 86400)
    } else if unit == seq![109u8, 111u8] {
        Some(30 * 86400)
    } else {
        None
    }
}

/// A duration's whole minutes: its amount (the leading run of digits, none
/// is no duration) times its unit's seconds, over 60, saturated at
/// `u64::MAX`; 0 for a unit that is none of them.
pub(crate) open spec fn duration_of(s: Seq<u8>) -> Option<u64> {
    let d = digit_run(s) as int;
    if d == 0 {
        None
    } else {
        Some(
            match unit_seconds(s.skip(d)) {
                Some(seconds) => saturate(decimal(s.take(d)) * seconds / 60),
                None => 0,
            },
        )
    }
}

/// Whether `#e <op> n` bounds event `e`: it is not met by zero events.
/// `>` always, `>=` and `=` above zero, `!=` at zero; never `<` or `<=`.
pub(crate) open spec fn bounds(op: Seq<u8>, n: nat) -> bool {
    op == seq![62u8] || (op == seq![62u8, 61u8] && n > 0) || (op == seq![61u8] && n > 0) || (op
        == seq![33u8, 61u8] && n == 0)
}

/// `n` in decimal digits, the first not 0 unless `n` is.
pub(crate) open spec fn decimal_bytes(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(48 + n) as u8]
    } else {
        decimal_bytes(n / 10).push((48 + n % 10) as u8)
    }
}

/// The digit run of `s` ends at `i` when every byte before `i` is a digit and
/// the byte at `i`, if any, is not.
proof fn lemma_digit_run(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
        forall|j: int| 0 <= j < i ==> is_digit(#[trigger] s[j]),
        i == s.len() || !is_digit(s[i]),
    ensures
        digit_run(s) == i,
    decreases i,
{
    if i > 0 {
        let t = s.drop_first();
        assert forall|j: int| 0 <= j < i - 1 implies is_digit(#[trigger] t[j]) by {
            assert(t[j] == s[j + 1]);
        }
        if i < s.len() {
            assert(t[i - 1] == s[i]);
        }
        lemma_digit_run(t, i - 1);
    }
}

/// Saturating each step of a decimal reading saturates the whole value.
proof fn lemma_wide_step(n: nat, k: nat)
    requires
        k <= 9,
    ensures
        ({
            let m = saturate_wide(n) as int * 10;
            let m = if m > u128::MAX {
                u128::MAX as int
            } else {
                m
            };
            if m + k > u128::MAX {
                u128::MAX as int
            } else {
                m + k
            }
        }) == saturate_wide(n * 10 + k) as int,
{
}

/// A product saturated at `u128::MAX`, in whole minutes, saturated at
/// `u64::MAX`, is the exact product's.
proof fn lemma_minutes(n: nat, seconds: nat)
    requires
        1 <= seconds <= 30 * 86400,
    ensures
        ({
            let p = saturate_wide(n) as int * seconds;
            let p = if p > u128::MAX {
                u128::MAX as int
            } else {
                p
            };
            saturate((p / 60) as nat)
        }) == saturate(n * seconds / 60),
{
    let w = saturate_wide(n) as int;
    assert(n * seconds >= n) by (nonlinear_arith)
        requires
            seconds >= 1,
    ;
    assert(w * seconds >= w) by (nonlinear_arith)
        requires
            seconds >= 1,
            w >= 0,
    ;
    if n * seconds > u128::MAX {
        assert(n * seconds / 60 >= u128::MAX as int / 60) by (nonlinear_arith)
            requires
                n * seconds > u128::MAX,
        ;
        if n > u128::MAX {
            assert(w == u128::MAX);
        }
    }
}

/// A count saturated at `u64::MAX`, times `per`, saturated, is the exact
/// product's.
proof fn lemma_count_times(n: nat, per: nat)
    ensures
        ({
            let p = saturate(n) as int * per;
            if p > u64::MAX {
                u64::MAX
            } else {
                p as u64
            }
        }) == saturate(n * per),
{
    if per >= 1 {
        assert(n * per >= n) by (nonlinear_arith)
            requires
                per >= 1,
        ;
        assert(u64::MAX as int * per >= u64::MAX) by (nonlinear_arith)
            requires
                per >= 1,
        ;
    } else {
        assert(n * per == 0 && saturate(n) as int * per == 0) by (nonlinear_arith)
            requires
                per == 0,
        ;
    }
}

/// `decimal_bytes(n)` is one or more digits, whose value is `n`.
proof fn lemma_decimal_bytes(n: nat)
    ensures
        decimal_bytes(n).len() >= 1,
        forall|j: int| 0 <= j < decimal_bytes(n).len() ==> is_digit(#[trigger] decimal_bytes(n)[j]),
        decimal(decimal_bytes(n)) == n,
    decreases n,
{
    if n >= 10 {
        lemma_decimal_bytes(n / 10);
        let s = decimal_bytes(n / 10);
        let b = decimal_bytes(n);
        assert(b.drop_last() =~= s);
        assert(digit_value(b.last()) == n % 10);
        assert(decimal(b) == decimal(s) * 10 + n % 10);
        assert(n == (n / 10) * 10 + n % 10);
    } else {
        let b = decimal_bytes(n);
        assert(b.drop_last() =~= Seq::<u8>::empty());
        assert(decimal(Seq::<u8>::empty()) == 0);
        assert(digit_value(b.last()) == n);
        assert(decimal(b) == decimal(b.drop_last()) * 10 + digit_value(b.last()));
    }
}

/// An ASCII character is its one byte in UTF-8.
proof fn lemma_ascii_scalar(c: char, b: u8)
    requires
        c as u32 == b as u32,
        b < 0x80u8,
    ensures
        vstd::utf8::encode_scalar(c as u32) == seq![b],
{
    assert((b as u32) & 0x7Fu32 == b as u32) by (bit_vector)
        requires
            b < 0x80u8,
    ;
    assert(vstd::utf8::encode_scalar(c as u32) =~= seq![b]);
}

/// Bytes `0..i` are ASCII in valid UTF-8: `i` is a char boundary.
proof fn lemma_ascii_boundary(bytes: Seq<u8>, i: int)
    requires
        vstd::utf8::valid_utf8(bytes),
        0 <= i <= bytes.len(),
        forall|j: int| 0 <= j < i ==> #[trigger] bytes[j] < 0x80u8,
    ensures
        vstd::utf8::is_char_boundary(bytes, i),
    decreases i,
{
    if i == 0 {
        vstd::utf8::is_char_boundary_start_end_of_seq(bytes);
    } else {
        lemma_ascii_boundary(bytes, i - 1);
        opentide_spec::lemma_char_end(bytes, i - 1);
    }
}

} // verus!

/// The closest of `candidates` to `name`, within two edits, by the shared
/// rule ([`opentide_core::suggest`]).
pub(crate) fn closest<'a>(
    name: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Option<&'a str> {
    opentide_core::suggest::closest_within(name, candidates, 2)
}

/// An RE2 pattern as Rust's `regex-syntax` reads it, or why RE2 refuses it
/// (`opentide_core::re2::check` under `Dialect::YARAL`, proved: it steps a
/// character at a time). A `{` that does not start a repetition is a literal
/// in RE2 and is escaped here; what RE2 refuses and `regex-syntax` takes
/// (`a**`, a count over 1000, alone or nested) is refused here (#4148).
///
/// The characters go through one buffer per thread, so a pattern costs the
/// output's allocation alone, as the byte rewrite before the proof did.
fn as_rust_pattern(pattern: &str) -> Result<String, String> {
    thread_local! {
        static CHARS: std::cell::RefCell<Vec<char>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let mut out = String::with_capacity(pattern.len() + 4);
    CHARS.with(|chars| {
        let mut chars = chars.borrow_mut();
        chars.clear();
        chars.extend(pattern.chars());
        match re2::check(&chars, Dialect::YARAL, &mut out) {
            Ok(()) => Ok(out),
            Err(refused) => Err(refusal_message(refused, &chars)),
        }
    })
}

/// RE2's words for what the reader refused, quoting the text its spans name.
fn refusal_message(refused: re2::Refusal, chars: &[char]) -> String {
    use re2::Refusal;
    let text = |from: usize, to: usize| -> String {
        chars.get(from..to).unwrap_or_default().iter().collect()
    };
    let max = re2::MAX_REPEAT;
    match refused {
        Refusal::TrailingBackslash => "trailing \\".to_owned(),
        Refusal::QuoteInClass => "invalid escape sequence: \\Q in a character class".to_owned(),
        Refusal::BackReference => "invalid escape sequence: RE2 has no back-references".to_owned(),
        Refusal::MissingBrace => "invalid escape sequence: missing }".to_owned(),
        Refusal::PosixClass(from, to) => {
            format!("invalid character class range: [:{}:]", text(from, to))
        }
        Refusal::PossessiveQuantifier => {
            "bad repetition operator: RE2 has no possessive repetition".to_owned()
        }
        Refusal::BadRepetition(operator) => {
            format!("bad repetition operator: `{operator}` repeats a repetition")
        }
        Refusal::RepetitionTooLarge => {
            format!("invalid repetition size: counts are at most {max}")
        }
        Refusal::NestedRepetition(from, to) => format!(
            "invalid repetition size: {}: nested counts multiply past {max}",
            text(from, to)
        ),
        Refusal::LookAround => "invalid perl operator: RE2 has no look-around".to_owned(),
        Refusal::AtomicGroup => "invalid perl operator: RE2 has no atomic groups".to_owned(),
        Refusal::GroupName(from, to) => {
            format!("invalid named capture group: `{}`", text(from, to))
        }
        Refusal::DuplicateGroupName(from, to) => {
            format!("duplicate capture group name: `{}`", text(from, to))
        }
        Refusal::TooDeep => format!("groups nested deeper than {}", re2::MAX_DEPTH),
        Refusal::Flag(flag) => format!("invalid perl operator: no flag `{flag}`"),
    }
}

/// Why RE2 refuses `pattern`, if it does: the reader's refusals, else whatever `regex-syntax`
/// refuses of the rewrite (with `\p{^X}` read as RE2 reads it, `\P{X}`), else a `\p{..}` of a
/// name `regex-syntax` takes and RE2 lacks (`\p{Letter}`).
pub(crate) fn regex_problem(pattern: &str) -> Option<String> {
    let rust = match as_rust_pattern(pattern) {
        Ok(rust) => rust,
        Err(why) => return Some(why),
    };
    match regex_syntax::ParserBuilder::new()
        .build()
        .parse(&re2::negations_flipped(&rust))
    {
        Err(e) => {
            let text = e.to_string();
            Some(
                text.lines()
                    .rev()
                    .find(|l| l.starts_with("error:"))
                    .map_or(text.clone(), |l| {
                        l.trim_start_matches("error:").trim().to_string()
                    }),
            )
        }
        // Only a pattern with a `\p` or `\P` can name a property: the others are not copied.
        Ok(_) if !pattern.contains(r"\p") && !pattern.contains(r"\P") => None,
        Ok(_) => {
            let chars: Vec<char> = pattern.chars().collect();
            re2::unknown_property(&chars).map(|(from, to)| {
                let name: String = chars[from..to].iter().collect();
                format!("invalid character class range: {name}")
            })
        }
    }
}

/// A pattern that starts with `.*` and has no anchor.
pub(crate) fn leading_wildcard(pattern: &str) -> bool {
    let mut p = pattern;
    // Inline flags first: `(?i).*x`.
    while let Some(rest) = p.strip_prefix("(?") {
        match rest.split_once(')') {
            Some((flags, after)) if flags.chars().all(|c| c.is_ascii_alphabetic() || c == '-') => {
                p = after;
            }
            _ => break,
        }
    }
    p.starts_with(".*")
}

impl Profile {
    pub(crate) fn noun(self) -> &'static str {
        match self {
            Profile::Rule => "rule",
            Profile::Search => "search",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn near_misses_within_two_edits_are_suggested() {
        let names = ["principal", "target", "src", "network"];
        // One and two edits, a swapped pair one edit.
        assert_eq!(closest("princpal", names.into_iter()), Some("principal"));
        assert_eq!(closest("targte", names.into_iter()), Some("target"));
        assert_eq!(closest("netwrk", names.into_iter()), Some("network"));
        // Ties go to the best-matching start, then the first in order.
        assert_eq!(closest("ab", ["ac", "ad"].into_iter()), Some("ac"));
        assert_eq!(closest("ab", ["ad", "ac"].into_iter()), Some("ac"));
        // Too far: nothing.
        assert_eq!(closest("hostname", names.into_iter()), None);
    }

    #[test]
    fn helpers_read_multi_byte_text() {
        assert_eq!(duration("5é😀"), Some((0, "é😀")));
        assert_eq!(duration("é"), None);
        assert_eq!(duration("2h"), Some((120, "h")));
        assert_eq!(as_rust_pattern("é{😀}").as_deref(), Ok(r"é\{😀}"));
        assert_eq!(as_rust_pattern("é{2,3}😀").as_deref(), Ok("é{2,3}😀"));
        assert_eq!(as_rust_pattern(r"\é\😀\/").as_deref(), Ok(r"\é\😀/"));
        assert_eq!(as_rust_pattern(r"\Qé😀\Eé").as_deref(), Ok("é😀é"));
        assert_eq!(as_rust_pattern(r"\Qé😀").as_deref(), Ok("é😀"));
        assert_eq!(as_rust_pattern(r"\012é").as_deref(), Ok(r"\x{a}é"));
        for pattern in ["é😀", r"(?é).*", r"\é\", r"\Q😀\", "{é", "é{😀,é}"] {
            for (i, _) in pattern.char_indices() {
                let _ = regex_problem(pattern.get(i..).unwrap());
                let _ = leading_wildcard(pattern.get(i..).unwrap());
            }
        }
        assert!(leading_wildcard("(?i).*é"));
        assert!(!leading_wildcard("(?é).*"));
    }

    /// Every `char`, quoted by `\Q..\E`, is escaped as `regex-syntax` escapes it: the kernel's
    /// `meta` is `regex_syntax::is_meta_character` (it replaced an `external_body` that was).
    #[test]
    fn a_quoted_character_is_escaped_as_regex_syntax_escapes_it() {
        for c in (0..=0x10_FFFF).filter_map(char::from_u32) {
            let pattern = format!(r"\Q{c}\E");
            assert_eq!(
                as_rust_pattern(&pattern),
                Ok(regex_syntax::escape(&c.to_string())),
                "{c:?}"
            );
        }
    }

    /// The scripts `regex-syntax` knows, for `re2::read`: looser than RE2's (`re2::Re2Scripts`);
    /// the comparison below skips a pattern `read` refuses for its property.
    struct Scripts;

    impl re2::Scripts for Scripts {
        fn known(&mut self, chars: &[char], from: usize, to: usize) -> bool {
            let name: String = chars.get(from..to).unwrap_or_default().iter().collect();
            regex_syntax::Parser::new()
                .parse(&format!("\\p{{Script={name}}}"))
                .is_ok()
        }
    }

    /// `regex_problem` and RE2's own reader (`opentide_core::re2::read`, Sigma's) agree on a
    /// random corpus rich in syntax (#4148), but where a flag group stands before a repetition
    /// (`a(?i)+`): RE2 repeats what came before the flags, `regex-syntax` finds nothing to
    /// repeat; and a property name RE2 does not have and `regex-syntax` reads loosely (`\\pp`
    /// is `\\pP` to it). The corpus held the rewrite to the byte rewrite it replaced until #4148 moved it
    /// to RE2.
    #[test]
    fn a_random_corpus_is_refused_as_re2_refuses_it() {
        let alphabet = [
            "\\",
            "Q",
            "E",
            "C",
            "/",
            "0",
            "1",
            "3",
            "7",
            "8",
            "9",
            "{",
            "}",
            ",",
            "[",
            "]",
            "(",
            ")",
            "?",
            "*",
            "+",
            "|",
            "^",
            "$",
            ".",
            "-",
            ":",
            "a",
            "b",
            "p",
            "x",
            "P",
            "L",
            "_",
            "<",
            "=",
            "!",
            "é",
            "😀",
            "\\Q",
            "\\E",
            "\\x{",
            "\\p{",
            "[:alpha:]",
            "{2,3}",
            "(?i)",
            "(?P<n>",
            "\\012",
            "\\1",
        ];
        let mut state: u64 = 4121;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut differ = Vec::new();
        for _ in 0..30_000 {
            let len = usize::try_from(next() % 14).unwrap_or(0);
            let pattern: String = (0..len)
                .map(|_| alphabet[usize::try_from(next() % 50).unwrap_or(0) % alphabet.len()])
                .collect();
            let chars: Vec<char> = pattern.chars().collect();
            let flags_repeated = ["(?i)*", "(?i)+", "(?i)?", "(?i){"]
                .iter()
                .any(|f| pattern.contains(f));
            let read = re2::read(&chars, &mut Scripts, &mut String::new());
            let property = matches!(read, Err(re2::Fault::BadProperty(..)));
            if !flags_repeated && !property && regex_problem(&pattern).is_some() != read.is_err() {
                differ.push(pattern);
            }
        }
        assert!(differ.is_empty(), "{differ:?}");
    }

    /// RE2's properties: `Any`, its categories and its scripts, by name; `regex-syntax` takes
    /// more (`Letter`, `sc=Greek`, `greek`), and RE2 refuses those; `\p{^X}` is `\P{X}`. Checked
    /// against google-re2 (#4148).
    #[test]
    fn a_property_is_one_re2_has() {
        for ok in [
            r"\p{L}",
            r"\pL",
            r"\pN",
            r"\p{Greek}",
            r"\P{Greek}",
            r"\p{^Greek}",
            r"\P{^Greek}",
            r"[\p{^Greek}]",
            r"\p{Any}",
            r"\p{Latin}",
            r"\p{Lu}",
            r"\\p{Letter}",
            r"\Q\p{Letter}\E",
            r"\Q\p{^Greek}\E",
            r"\\p{^Greek}",
            r"\Q\\\p{Letter}\E",
            r"\Q\p{Letter}",
            r"\Q\\E\p{Greek}",
        ] {
            assert_eq!(regex_problem(ok), None, "{ok}");
        }
        for (bad, name) in [
            (r"\p{Letter}", r"\p{Letter}"),
            (r"\P{Letter}", r"\P{Letter}"),
            (r"\p{Alphabetic}", r"\p{Alphabetic}"),
            (r"\p{sc=Greek}", r"\p{sc=Greek}"),
            (r"\p{IsGreek}", r"\p{IsGreek}"),
            (r"\p{greek}", r"\p{greek}"),
            (r"[\p{Letter}]", r"\p{Letter}"),
            (r"a\p{Letter}b", r"\p{Letter}"),
            // `\\` inside `\Q..\E` is not a quoted backslash: `\E` ends the run.
            (r"\Q\\E\p{Letter}", r"\p{Letter}"),
        ] {
            assert_eq!(
                regex_problem(bad).as_deref(),
                Some(format!("invalid character class range: {name}").as_str()),
                "{bad}"
            );
        }
        // No brace: the name is the one character after `\p`, whatever it is. RE2 refuses each;
        // `regex-syntax` refuses them first, in its own words.
        for bad in [r"\p^", r"\p^L", r"\pé", r"\p{é}", r"[\p^]"] {
            assert_eq!(
                regex_problem(bad).as_deref(),
                Some("Unicode property not found"),
                "{bad}"
            );
        }
    }

    /// A `\E` that closes no `\Q` is an error in RE2 (`invalid escape sequence: \E`), whatever
    /// follows it, so `\E\p{Letter}` and `\E\p{Greek}` are both refused.
    #[test]
    fn a_lone_end_of_quote_is_refused_before_the_property() {
        for pattern in [r"\E\p{Letter}", r"\E\p{Greek}"] {
            assert_eq!(
                regex_problem(pattern).as_deref(),
                Some("unrecognized escape sequence"),
                "{pattern}"
            );
        }
    }

    /// RE2's script names are its own list, exact and case-sensitive: the ISO 15924 aliases,
    /// the names `regex-syntax` normalises and the scripts of a newer Unicode are refused,
    /// negated or not. Checked against google-re2.
    #[test]
    fn only_re2s_script_names_are_taken() {
        for name in [
            "Latin",
            "Old_Italic",
            "Tai_Tham",
            "Nko",
            "SignWriting",
            "Nag_Mundari",
        ] {
            assert_eq!(regex_problem(&format!(r"\p{{{name}}}")), None, "{name}");
        }
        for name in [
            "Latn",
            "Hani",
            "Zyyy",
            "Olditalic",
            "Taitham",
            "N_Ko",
            "Qaac",
            "latin",
            "Garay",
            "Todhri",
            "Signwriting",
        ] {
            let escape = format!(r"\p{{{name}}}");
            let message = format!("invalid character class range: {escape}");
            assert_eq!(regex_problem(&escape), Some(message), "{name}");
        }
        // Names `regex-syntax` refuses too, so they are refused in its words.
        for (name, why) in [
            ("Unknown", "Unicode property value not found"),
            ("Katakana_Or_Hiragana", "Unicode property value not found"),
        ] {
            assert_eq!(
                regex_problem(&format!(r"\p{{{name}}}")).as_deref(),
                Some(why),
                "{name}"
            );
        }
        for (bad, escape) in [
            (r"\p{^Latn}", r"\p{^Latn}"),
            (r"\P{^Adlm}", r"\P{^Adlm}"),
            (r"[^\p{^Olditalic}]", r"\p{^Olditalic}"),
        ] {
            assert_eq!(
                regex_problem(bad),
                Some(format!("invalid character class range: {escape}")),
                "{bad}"
            );
        }
        for ok in [r"\p{^Greek}", r"\P{^Adlam}"] {
            assert_eq!(regex_problem(ok), None, "{ok}");
        }
    }

    #[test]
    fn re2_patterns() {
        assert!(regex_problem(r"\\(winword|excel)\.exe$").is_none());
        assert!(regex_problem(r"a{").is_none());
        assert!(regex_problem(r"\{[0-9]+}").is_none());
        assert!(regex_problem(r"a/b\/c").is_none());
        assert!(regex_problem(r"(a").is_some());
        assert!(regex_problem(r"(?=a)").is_some());
        assert!(regex_problem(r"\1").is_some());
        assert!(regex_problem(r"\0").is_none());
        assert!(regex_problem(r"\012x").is_none());
        // RE2 quoting and the any-byte escape (regex-syntax has neither).
        assert!(regex_problem(r"\Q.exe\E$").is_none());
        assert!(regex_problem(r"\Qa(b").is_none());
        assert!(regex_problem(r"a\Cb").is_none());
    }

    /// RE2's braced escapes, which the reader used to split (#4148): `\p{L}` and `\x{263a}`
    /// were refused. Checked against google-re2.
    #[test]
    fn braced_escapes_are_re2s() {
        for ok in [
            r"\p{L}",
            r"\P{L}",
            r"\x{263a}",
            r"a\p{Greek}+b",
            r"[\x{263a}\p{L}]",
            r"\pN",
        ] {
            assert!(regex_problem(ok).is_none(), "{ok}: {:?}", regex_problem(ok));
        }
        assert_eq!(as_rust_pattern(r"\p{L}").as_deref(), Ok(r"\p{L}"));
        assert_eq!(as_rust_pattern(r"\x{263a}").as_deref(), Ok(r"\x{263a}"));
        assert_eq!(
            regex_problem(r"\x{263a"),
            Some("invalid escape sequence: missing }".to_owned())
        );
    }

    /// What RE2 refuses and `regex-syntax` takes is refused (#4148): a repetition of a
    /// repetition, a count over 1000, alone or nested. Checked against google-re2.
    #[test]
    fn what_re2_refuses_is_refused() {
        for (bad, why) in [
            ("a**", "bad repetition operator: `*` repeats a repetition"),
            ("a{2}*", "bad repetition operator: `*` repeats a repetition"),
            (
                "a{2}{3}",
                "bad repetition operator: `{` repeats a repetition",
            ),
            (
                "a*+",
                "bad repetition operator: RE2 has no possessive repetition",
            ),
            (
                "a{1001}",
                "invalid repetition size: counts are at most 1000",
            ),
            (
                "(a{500}){3}",
                "invalid repetition size: {3}: nested counts multiply past 1000",
            ),
        ] {
            assert_eq!(regex_problem(bad).as_deref(), Some(why), "{bad}");
        }
        for ok in [
            "a*?",
            "a??",
            "[a**]",
            "[a*+]",
            "(a{10}){3}",
            "a{1000}",
            "[]a]",
        ] {
            assert!(regex_problem(ok).is_none(), "{ok}: {:?}", regex_problem(ok));
        }
    }

    #[test]
    fn leading_wildcards() {
        assert!(leading_wildcard(".*evil"));
        assert!(leading_wildcard("(?i).*evil"));
        assert!(!leading_wildcard("^.*evil"));
        assert!(!leading_wildcard("evil.*"));
    }

    #[test]
    fn durations() {
        assert_eq!(duration("30m"), Some((30, "m")));
        assert_eq!(duration("2d"), Some((2 * DAY, "d")));
        assert_eq!(duration("10x"), Some((0, "x")));
        // An amount too large for `u64` saturates, as a count does (#2642).
        assert_eq!(duration("99999999999999999999m"), Some((u64::MAX, "m")));
        assert_eq!(duration("99999999999999999999d"), Some((u64::MAX, "d")));
        assert_eq!(
            duration("99999999999999999999s"),
            Some((1_666_666_666_666_666_666, "s"))
        );
        assert_eq!(duration("m"), None);
        assert_eq!(integer("42"), Some(42));
        assert_eq!(integer("99999999999999999999"), Some(u64::MAX));
        assert_eq!(integer("+4"), None);
        assert_eq!(integer(""), None);
        assert_eq!(format_minutes(14 * DAY), "14d");
        assert_eq!(format_minutes(72 * 60), "72h");
    }
}
