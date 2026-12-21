//! The yara-l-1.0 facts the checks share: section order and profiles,
//! Google's limits, durations, near-miss suggestions and RE2 patterns. None of
//! it reads a tree.

use crate::Profile;
use opentide_core::re2::{self, Dialect, Refusal};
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

/// An RE2 pattern as Rust's `regex-syntax` reads it, by `d`'s reading: a `{` that does not
/// start a repetition is a literal in RE2 and must be escaped here
/// (`opentide_core::re2::rewrite`, proved: it steps a character at a time); or why RE2
/// refuses it (`Dialect::YARAL` refuses a repetition of a repetition and a count over 1000, alone
/// or nested, only).
///
/// The characters go through one buffer per thread, so a pattern costs the
/// output's allocation alone, as the byte rewrite before the proof did.
fn rewritten(pattern: &str, d: Dialect) -> Result<String, Refusal> {
    thread_local! {
        static CHARS: std::cell::RefCell<Vec<char>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let mut out = String::with_capacity(pattern.len() + 4);
    CHARS.with(|chars| {
        let mut chars = chars.borrow_mut();
        chars.clear();
        chars.extend(pattern.chars());
        re2::rewrite(&chars, d, &mut out)
    })?;
    Ok(out)
}

/// What the kernel's refusal says, as Exabeam says it. `Dialect::YARAL` refuses only these three;
/// the others (which it never reads) get the general message.
fn refusal_message(refusal: Refusal) -> String {
    match refusal {
        Refusal::BadRepetition(operator) => format!("bad repetition operator: {operator}"),
        Refusal::PossessiveQuantifier => "possessive quantifiers are not RE2".to_owned(),
        Refusal::RepetitionTooLarge => {
            format!(
                "bad repetition operator: counts are at most {}",
                re2::MAX_REPEAT
            )
        }
        _ => "invalid regular expression".to_owned(),
    }
}

/// The scripts `regex-syntax` knows, the one question the RE2 reader asks of its host
/// (`opentide_core::re2::property`).
struct Scripts;

impl re2::Scripts for Scripts {
    fn known(&mut self, chars: &[char], from: usize, to: usize) -> bool {
        let name: String = chars.get(from..to).unwrap_or_default().iter().collect();
        regex_syntax::ParserBuilder::new()
            .build()
            .parse(&format!("\\p{{Script={name}}}"))
            .is_ok()
    }
}

/// The first `\p{..}`, `\P{..}` or `\pX` of `pattern` that names a property RE2 lacks (`regex-syntax`
/// takes `\p{Letter}`, `\p{Alphabetic}`, `\p{sc=Greek}` and `\p{greek}`; RE2 refuses them), as
/// written. An escaped backslash and a `\Q..\E` run hold none.
fn unknown_property(pattern: &str) -> Option<String> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut i = 0;
    while let Some(&c) = chars.get(i) {
        if c != '\\' {
            i += 1;
            continue;
        }
        match chars.get(i + 1) {
            None => break,
            Some('Q') => {
                i += 2;
                while i < chars.len()
                    && !(chars.get(i) == Some(&'\\') && chars.get(i + 1) == Some(&'E'))
                {
                    i += 1;
                }
                i += 2;
            }
            Some('p' | 'P') => {
                let (from, to, end) = if chars.get(i + 2) == Some(&'{') {
                    let rest = chars.get(i + 3..).unwrap_or_default();
                    let Some(close) = rest.iter().position(|&c| c == '}') else {
                        // No `}`: `regex-syntax` refuses it.
                        i += 2;
                        continue;
                    };
                    (i + 3, i + 3 + close, i + 4 + close)
                } else if chars.get(i + 2).is_some() {
                    (i + 2, i + 3, i + 3)
                } else {
                    break;
                };
                let name = chars.get(from..to).unwrap_or_default();
                if !re2::property(name, &mut Scripts) {
                    return Some(chars.get(i..end).unwrap_or_default().iter().collect());
                }
                i = end;
            }
            Some(_) => i += 2,
        }
    }
    None
}

/// `rust` with each `\p{^X}` written `\P{X}` and each `\P{^X}` `\p{X}`: RE2 negates a property
/// that way, `regex-syntax` does not read the `^`. An escaped backslash is skipped.
fn negations_flipped(rust: &str) -> String {
    let mut out = String::with_capacity(rust.len());
    let mut chars = rust.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(c);
        if c != '\\' {
            continue;
        }
        let Some(next) = chars.next() else { break };
        if (next == 'p' || next == 'P') && chars.clone().take(2).eq(['{', '^']) {
            chars.next();
            chars.next();
            out.push(if next == 'p' { 'P' } else { 'p' });
            out.push('{');
        } else {
            out.push(next);
        }
    }
    out
}

/// Why RE2 refuses `pattern`, if it does: the kernel's refusal of a repetition of a
/// repetition or of a count over 1000, else whatever `regex-syntax` refuses of the rewrite, else
/// a `\p{..}` of a name `regex-syntax` takes and RE2 lacks.
pub(crate) fn regex_problem(pattern: &str) -> Option<String> {
    let rust = match rewritten(pattern, Dialect::YARAL) {
        Ok(rust) => rust,
        Err(refusal) => return Some(refusal_message(refusal)),
    };
    match regex_syntax::ParserBuilder::new()
        .build()
        .parse(&negations_flipped(&rust))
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
        Ok(_) => {
            unknown_property(pattern).map(|name| format!("invalid character class range: {name}"))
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
        assert_eq!(as_rust_pattern("é{😀}"), r"é\{😀}");
        assert_eq!(as_rust_pattern("é{2,3}😀"), "é{2,3}😀");
        assert_eq!(as_rust_pattern(r"\é\😀\/"), r"\é\😀/");
        assert_eq!(as_rust_pattern(r"\Qé😀\Eé"), "é😀é");
        assert_eq!(as_rust_pattern(r"\Qé😀"), "é😀");
        assert_eq!(as_rust_pattern(r"\012é"), r"\x{a}é");
        for pattern in ["é😀", r"(?é).*", r"\é\", r"\Q😀\", "{é", "é{😀,é}"] {
            for (i, _) in pattern.char_indices() {
                let _ = regex_problem(pattern.get(i..).unwrap());
                let _ = leading_wildcard(pattern.get(i..).unwrap());
            }
        }
        assert!(leading_wildcard("(?i).*é"));
        assert!(!leading_wildcard("(?é).*"));
    }

    /// YARA-L's reading, which cannot refuse a pattern of the corpora below.
    fn as_rust_pattern(pattern: &str) -> String {
        rewritten(pattern, Dialect::YARAL).unwrap_or_else(|r| panic!("{pattern:?}: {r:?}"))
    }

    /// The reader YARA-L had before #4148: the braces of `\p{..}` and `\x{..}` not read, a
    /// repetition of a repetition and a count over 1000 not refused. The kernel under those
    /// three switches off is the byte rewrite still.
    const LEGACY: Dialect = Dialect {
        braced: false,
        stacked: false,
        counts: false,
        ..Dialect::YARAL
    };

    fn legacy_pattern(pattern: &str) -> String {
        rewritten(pattern, LEGACY).unwrap_or_else(|r| panic!("{pattern:?}: {r:?}"))
    }

    /// The rewrite as it was before the proof (#2647): bytes, `cut` and
    /// `utf8_extra`, a byte at a time.
    fn as_rust_pattern_as_before(pattern: &str) -> String {
        use crate::cut;
        let bytes = pattern.as_bytes();
        let mut out = String::with_capacity(pattern.len() + 4);
        let mut i = 0;
        let mut class = false;
        while i < bytes.len() {
            let c = bytes[i];
            if c == b'\\' && i + 1 < bytes.len() {
                let next = bytes[i + 1];
                // RE2 octal escapes: `\0`, or two or three octal digits (`\12`).
                // A single non-zero digit is a backreference, which RE2 refuses.
                let octal = bytes[i + 1..]
                    .iter()
                    .take(3)
                    .take_while(|b| (b'0'..=b'7').contains(b))
                    .count();
                if octal > 0 && (next == b'0' || octal > 1) {
                    let digits = cut(pattern, i + 1, i + 1 + octal);
                    let value = u32::from_str_radix(digits, 8).unwrap_or(0);
                    out.push_str(&format!("\\x{{{value:x}}}"));
                    i += 1 + octal;
                    continue;
                }
                // RE2 `\Q…\E` quotes a literal run (to `\E` or the end).
                if next == b'Q' {
                    let rest = cut(pattern, i + 2, pattern.len());
                    let (quoted, consumed) = match rest.split_once("\\E") {
                        Some((quoted, _)) => (quoted, quoted.len() + 2),
                        None => (rest, rest.len()),
                    };
                    out.push_str(&regex_syntax::escape(quoted));
                    i += 2 + consumed;
                    continue;
                }
                // RE2 `\C` is any byte; only the pattern's validity is checked here.
                if next == b'C' {
                    out.push('.');
                    i += 2;
                    continue;
                }
                // `\/` is a literal slash in a YARA-L regex literal.
                if next == b'/' {
                    out.push('/');
                } else {
                    out.push_str(cut(pattern, i, i + 2 + utf8_extra_as_before(bytes[i + 1])));
                    i += utf8_extra_as_before(bytes[i + 1]);
                }
                i += 2;
                continue;
            }
            if c == b'[' {
                class = true;
            } else if c == b']' {
                class = false;
            } else if c == b'{' && !class {
                let rest = cut(pattern, i + 1, pattern.len());
                let repetition = rest.split_once('}').is_some_and(|(inside, _)| {
                    let (lo, hi) = inside.split_once(',').unwrap_or((inside, "0"));
                    !lo.is_empty()
                        && lo.bytes().all(|b| b.is_ascii_digit())
                        && hi.bytes().all(|b| b.is_ascii_digit())
                });
                if !repetition {
                    out.push_str("\\{");
                    i += 1;
                    continue;
                }
            }
            let len = 1 + utf8_extra_as_before(c);
            out.push_str(cut(pattern, i, i + len));
            i += len;
        }
        out
    }

    fn utf8_extra_as_before(first: u8) -> usize {
        match first {
            0xF0..=0xFF => 3,
            0xE0..=0xEF => 2,
            0xC0..=0xDF => 1,
            _ => 0,
        }
    }

    #[test]
    fn the_proved_rewrite_is_the_byte_rewrite() {
        let alphabet = [
            "\\", "Q", "E", "C", "/", "0", "1", "7", "8", "{", "}", ",", "[", "]", "2", "a", "é",
            "😀",
        ];
        let mut patterns = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            let mut next = Vec::new();
            for p in &frontier {
                for a in alphabet {
                    next.push(format!("{p}{a}"));
                }
            }
            patterns.extend(next.iter().cloned());
            frontier = next;
        }
        for pattern in &patterns {
            assert_eq!(
                as_rust_pattern(pattern),
                as_rust_pattern_as_before(pattern),
                "{pattern:?}"
            );
        }
    }

    /// Every `char`, quoted by `\Q..\E`, is escaped as `regex-syntax` escapes it: the kernel's
    /// `meta` is `regex_syntax::is_meta_character` (it replaced an `external_body` that was).
    #[test]
    fn a_quoted_character_is_escaped_as_regex_syntax_escapes_it() {
        for c in (0..=0x10_FFFF).filter_map(char::from_u32) {
            let pattern = format!(r"\Q{c}\E");
            assert_eq!(
                as_rust_pattern(&pattern),
                regex_syntax::escape(&c.to_string()),
                "{c:?}"
            );
        }
    }

    /// The old rewrite and the kernel agree on a random corpus rich in syntax, and
    /// `regex_problem` (the rewrite, then `regex-syntax`) with them.
    #[test]
    fn the_kernel_rewrites_a_random_corpus_as_the_byte_rewrite_did() {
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
        for _ in 0..30_000 {
            let len = usize::try_from(next() % 14).unwrap_or(0);
            let pattern: String = (0..len)
                .map(|_| alphabet[usize::try_from(next() % 50).unwrap_or(0) % alphabet.len()])
                .collect();
            let before = as_rust_pattern_as_before(&pattern);
            assert_eq!(legacy_pattern(&pattern), before, "{pattern:?}");
            let problem_before = regex_syntax::ParserBuilder::new()
                .build()
                .parse(&before)
                .err()
                .is_some();
            // The two intended differences (#4148): the braces of `\p{..}` and `\x{..}`, and a
            // repetition of a repetition. Where the current reading differs from the old
            // one, it is one of them; everywhere else the two agree.
            match rewritten(&pattern, Dialect::YARAL) {
                Err(_) => assert!(
                    pattern.contains(['*', '+', '?', '}']),
                    "{pattern:?} refused without a repetition"
                ),
                Ok(now) => {
                    if !(pattern.contains("\\p{") || pattern.contains("\\x{")) {
                        assert_eq!(now, before, "{pattern:?}");
                    }
                }
            }
            if let Some(problem) = regex_problem(&pattern) {
                let refused_before = problem_before
                    || problem.starts_with("bad repetition operator")
                    || problem.starts_with("possessive");
                assert!(
                    refused_before
                        || pattern.contains("\\p{")
                        || pattern.contains("\\x{")
                        // A property `regex-syntax` takes and RE2 lacks (`\Pp`).
                        || (problem.starts_with("invalid character class range")
                            && (pattern.contains("\\p") || pattern.contains("\\P"))),
                    "{pattern:?}: {problem}"
                );
            } else if problem_before {
                assert!(
                    pattern.contains("\\p{") || pattern.contains("\\x{"),
                    "{pattern:?} accepted now, refused before"
                );
            }
        }
    }

    /// What #4148 changed: `\p{..}`, `\P{..}` and `\x{..}` read their braces, a repetition of a
    /// repetition is refused (as RE2 does), and nothing else moved.
    #[test]
    fn braces_are_read_and_a_repetition_of_a_repetition_is_refused() {
        for ok in [
            r"\p{L}",
            r"\P{Greek}",
            r"\x{263a}",
            r"[\p{L}]",
            r"a\p{L}+",
            r"a*?",
            r"a{2}?",
            r"a??",
            r"[a**]",
            r"a*]*",
            r"a*b*",
            r"(a*)*",
            r"a{1000}",
            r"a+?b",
            // A `]` the rewrite takes to close a class, in a class RE2 reads on: these are valid RE2.
            r"[]+*]",
            r"[^]*+]",
            r"[[:alpha:]+*]",
        ] {
            assert_eq!(regex_problem(ok), None, "{ok}");
        }
        assert_eq!(as_rust_pattern(r"\p{L}"), r"\p{L}");
        assert_eq!(as_rust_pattern(r"\x{263a}"), r"\x{263a}");
        for (bad, message) in [
            ("a**", "bad repetition operator: *"),
            ("a*+", "possessive quantifiers are not RE2"),
            ("a++", "possessive quantifiers are not RE2"),
            ("a{2}{3}", "bad repetition operator: {"),
            ("a*{2}", "bad repetition operator: {"),
            ("a{2}*", "bad repetition operator: *"),
            ("a???", "bad repetition operator: ?"),
            ("a*??", "bad repetition operator: ?"),
            (
                "a{1001}",
                "bad repetition operator: counts are at most 1000",
            ),
            (
                "(a{500}){3}",
                "bad repetition operator: counts are at most 1000",
            ),
        ] {
            assert_eq!(regex_problem(bad).as_deref(), Some(message), "{bad}");
        }
        // A missing brace is still `regex-syntax`'s to refuse.
        assert!(regex_problem(r"\p{L").is_some());
        assert_eq!(as_rust_pattern(r"\p{L"), r"\p\{L");
    }

    /// RE2's properties: `Any`, its categories and its scripts, by name; `regex-syntax` takes
    /// more (`Letter`, `sc=Greek`, `greek`), and RE2 refuses those.
    #[test]
    fn a_property_is_one_re2_has() {
        for ok in [
            r"\p{L}",
            r"\pL",
            r"\p{Greek}",
            r"\P{Greek}",
            r"\p{^Greek}",
            r"\P{^Greek}",
            r"\p{Any}",
            r"\p{Latin}",
            r"\p{Lu}",
            r"\p{Old_Italic}",
            r"[\p{L}\pN]",
            r"\\pX",
            r"\Q\p{Letter}\E",
            r"a\\p{Letter}",
            r"\p{L}\p{Greek}+",
        ] {
            assert_eq!(regex_problem(ok), None, "{ok}");
        }
        for bad in [
            r"\p{Letter}",
            r"\p{Alphabetic}",
            r"\p{sc=Greek}",
            r"\p{greek}",
            r"\P{Letter}",
            r"\p{^Letter}",
            r"[\p{Letter}]",
            r"a\p{L}\p{Alphabetic}",
            r"\\\p{Letter}",
        ] {
            let problem = regex_problem(bad);
            assert!(
                problem
                    .as_deref()
                    .is_some_and(|p| p.starts_with("invalid character class range: ")),
                "{bad}: {problem:?}"
            );
        }
        // A name `regex-syntax` itself lacks is its own refusal.
        assert!(regex_problem(r"\pX").is_some());
        assert!(regex_problem(r"\p{Nope}").is_some());
        assert_eq!(
            regex_problem(r"\p{Letter}").as_deref(),
            Some(r"invalid character class range: \p{Letter}")
        );
        assert_eq!(
            regex_problem(r"x\p{L}\p{Alphabetic}").as_deref(),
            Some(r"invalid character class range: \p{Alphabetic}")
        );
        assert_eq!(
            regex_problem(r"\p{sc=Greek}").as_deref(),
            Some(r"invalid character class range: \p{sc=Greek}")
        );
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
