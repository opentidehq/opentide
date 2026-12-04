//! The yara-l-1.0 facts the checks share: section order and profiles,
//! Google's limits, durations, near-miss suggestions and RE2 patterns. None of
//! it reads a tree.

use crate::Profile;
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
verus! {

/// Minutes in a day.
pub(crate) const DAY: u64 = 24 * 60;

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

/// The leading run of ASCII digits of `b`: where it ends, and its value
/// saturated at `u128::MAX`.
fn leading_digits(b: &[u8]) -> (r: (usize, u128))
    ensures
        r.0 == digit_run(b@),
        r.0 <= b@.len(),
        forall|j: int| 0 <= j < r.0 ==> is_digit(#[trigger] b@[j]),
        r.1 == saturate_wide(decimal(b@.take(r.0 as int))),
{
    let mut i: usize = 0;
    let mut value: u128 = 0;
    proof {
        assert(b@.take(0) =~= Seq::<u8>::empty());
    }
    while i < b.len() && b[i] >= b'0' && b[i] <= b'9'
        invariant
            i <= b@.len(),
            forall|j: int| 0 <= j < i ==> is_digit(#[trigger] b@[j]),
            value == saturate_wide(decimal(b@.take(i as int))),
        decreases b@.len() - i,
    {
        let k = b[i] - b'0';
        proof {
            assert(b@.take(i + 1) =~= b@.take(i as int).push(b@[i as int]));
            opentide_spec::lemma_decimal_push(b@.take(i as int), b@[i as int]);
            lemma_wide_step(decimal(b@.take(i as int)), k as nat);
        }
        value = value.saturating_mul(10).saturating_add(u128::from(k));
        i += 1;
    }
    proof {
        lemma_digit_run(b@, i as int);
    }
    (i, value)
}

/// `value`, or `u64::MAX` when it does not fit.
#[expect(clippy::cast_possible_truncation, reason = "the value fits: it is at most u64::MAX")]
fn narrow(value: u128) -> (r: u64)
    ensures
        r == saturate(value as nat),
{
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
pub(crate) fn integer(text: &str) -> (r: Option<u64>)
    ensures
        r == integer_of(text.spec_bytes()),
{
    let b = text.as_bytes();
    let (d, value) = leading_digits(b);
    if d == 0 || d < b.len() {
        return None;
    }
    proof {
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
pub(crate) fn duration(text: &str) -> (r: Option<(u64, &str)>)
    ensures
        r is Some <==> duration_of(text.spec_bytes()) is Some,
        r matches Some((minutes, unit)) ==> duration_of(text.spec_bytes()) == Some(minutes)
            && unit.spec_bytes() == text.spec_bytes().skip(digit_run(text.spec_bytes()) as int),
{
    let b = text.as_bytes();
    // ASCII digits: as many bytes as characters.
    let (digits, amount) = leading_digits(b);
    if digits == 0 {
        return None;
    }
    proof {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        lemma_ascii_boundary(b@, digits as int);
    }
    let (_, unit) = text.split_at(digits);
    let u = unit.as_bytes();
    proof {
        assert(u@ == b@.skip(digits as int));
    }
    let seconds: u128 = if u.len() == 1 && u[0] == b's' {
        proof {
            assert(u@ =~= seq![115u8]);
        }
        1
    } else if u.len() == 1 && u[0] == b'm' {
        proof {
            assert(u@ =~= seq![109u8]);
        }
        60
    } else if u.len() == 1 && u[0] == b'h' {
        proof {
            assert(u@ =~= seq![104u8]);
        }
        60 * 60
    } else if u.len() == 1 && u[0] == b'd' {
        proof {
            assert(u@ =~= seq![100u8]);
        }
        60 * u128::from(DAY)
    } else if u.len() == 1 && u[0] == b'w' {
        proof {
            assert(u@ =~= seq![119u8]);
        }
        7 * 60 * u128::from(DAY)
    } else if u.len() == 2 && u[0] == b'm' && u[1] == b'o' {
        proof {
            assert(u@ =~= seq![109u8, 111u8]);
        }
        30 * 60 * u128::from(DAY)
    } else {
        proof {
            assert(unit_seconds(u@) is None);
        }
        return Some((0, unit));
    };
    proof {
        lemma_minutes(decimal(b@.take(digits as int)), seconds as nat);
    }
    Some((narrow(amount.saturating_mul(seconds) / 60), unit))
}

/// Appends `n` in decimal digits.
fn push_decimal(out: &mut String, n: u64)
    ensures
        vstd::utf8::encode_utf8(final(out)@) == vstd::utf8::encode_utf8(old(out)@)
            + decimal_bytes(n as nat),
    decreases n,
{
    if n >= 10 {
        push_decimal(out, n / 10);
    }
    let byte = b'0' + (n % 10) as u8;
    let digit = byte as char;
    let ghost before = out@;
    out.push(digit);
    proof {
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
pub(crate) fn format_minutes(minutes: u64) -> (r: String)
    ensures
        duration_of(vstd::utf8::encode_utf8(r@)) == Some(minutes),
{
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
    let ghost digits = out@;
    out.push(unit);
    proof {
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
pub(crate) fn unit_window(count: Option<&str>, per: u64) -> (r: Option<u64>)
    ensures
        count is None ==> r == Some(per),
        count matches Some(t) ==> r == (match integer_of(t.spec_bytes()) {
            Some(_) => Some(saturate(decimal(t.spec_bytes()) * per as nat)),
            None => None,
        }),
{
    match count {
        None => Some(per),
        Some(text) => match integer(text) {
            Some(n) => {
                proof {
                    lemma_count_times(decimal(text.spec_bytes()), per as nat);
                }
                Some(n.saturating_mul(per))
            },
            None => None,
        },
    }
}

/// Whether `#e <op> number` bounds event `e` (it is not met by zero events);
/// `None` when `number` is not an integer literal.
///
/// Proved (#2642): `bounds` of the literal's exact value; no fallback to 0.
pub(crate) fn count_bounds(op: &str, number: &str) -> (r: Option<bool>)
    ensures
        r is Some <==> integer_of(number.spec_bytes()) is Some,
        r matches Some(b) ==> b == bounds(op.spec_bytes(), decimal(number.spec_bytes())),
{
    let n = integer(number)?;
    let o = op.as_bytes();
    let gt = o.len() == 1 && o[0] == b'>';
    let ge = o.len() == 2 && o[0] == b'>' && o[1] == b'=';
    let eq = o.len() == 1 && o[0] == b'=';
    let ne = o.len() == 2 && o[0] == b'!' && o[1] == b'=';
    proof {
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

} // verus!

/// The closest of `candidates` to `name`, within two edits, by the shared
/// rule ([`opentide_core::suggest`]).
pub(crate) fn closest<'a>(
    name: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Option<&'a str> {
    opentide_core::suggest::closest_within(name, candidates, 2)
}

verus! {

// The rewrite of an RE2 pattern for `regex-syntax` is proved with Verus
// (#2647, `.agents/skills/verus/SKILL.md`), over the pattern's characters:
// no pattern panics it (every index stays inside the pattern, every count
// fits, and each step moves the cursor forward, a character at a time, so
// always onto a char boundary of the text), and the output is the pattern
// rewritten piece by piece (`rewrites`), so every character is kept.

/// Whether `regex-syntax` escapes `c` as a literal: uninterpreted in the
/// proof (`regex_syntax::is_meta_character` is the edge), which holds for
/// any answer.
pub uninterp spec fn meta(c: char) -> bool;

/// `regex_syntax::is_meta_character`.
#[verifier::external_body]
fn is_meta(c: char) -> (r: bool)
    ensures
        r == meta(c),
{
    regex_syntax::is_meta_character(c)
}

/// The lower-case hex digit of `d`, below 16.
pub open spec fn hex_digit(d: nat) -> char {
    if d < 10 {
        ((48 + d) as u8) as char
    } else {
        ((87 + d) as u8) as char
    }
}

/// The lower-case hex digits of `v`, without leading zeros.
pub open spec fn hex_digits(v: nat) -> Seq<char>
    decreases v,
{
    if v < 16 {
        seq![hex_digit(v)]
    } else {
        hex_digits(v / 16).push(hex_digit(v % 16))
    }
}

/// `\x{H}`: the code point `v` as the `regex` crate reads it, `H` its
/// lower-case hex digits.
pub open spec fn hex(v: nat) -> Seq<char> {
    seq!['\\', 'x', '{'] + hex_digits(v) + seq!['}']
}

/// An octal digit.
pub open spec fn is_octal(c: char) -> bool {
    matches!(c, '0'..='7')
}

/// The value of octal digits, the most significant first.
pub open spec fn octal(digits: Seq<char>) -> nat
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        octal(digits.drop_last()) * 8 + (digits.last() as u32 - 48) as nat
    }
}

/// An octal escape RE2 reads: a backslash and one to three octal digits that
/// are `\0`, or two or three of them (a single non-zero digit is a
/// backreference, which RE2 refuses).
pub open spec fn is_octal_escape(piece: Seq<char>) -> bool {
    &&& 2 <= piece.len() <= 4
    &&& piece[0] == '\\'
    &&& forall|k: int| 1 <= k < piece.len() ==> is_octal(#[trigger] piece[k])
    &&& piece[1] == '0' || piece.len() > 2
}

/// `q` as `regex_syntax::escape` writes it: each character as itself, or
/// after a backslash when it is a meta character.
pub open spec fn escaped(q: Seq<char>) -> Seq<char>
    decreases q.len(),
{
    if q.len() == 0 {
        Seq::empty()
    } else {
        escaped(q.drop_last()) + if meta(q.last()) {
            seq!['\\', q.last()]
        } else {
            seq![q.last()]
        }
    }
}

/// What the rewrite writes for a piece of the pattern: the piece as written;
/// a `{` that starts no repetition after a backslash; an escaped `/` as the
/// `/`; an octal escape as the code point it names (`\012` as `\x{a}`); a
/// quoted run (`\Q`, the characters, and `\E` unless the pattern ends first)
/// as the characters, escaped; and the any-byte `\C` as `.`, which
/// `regex-syntax` has no escape for.
pub open spec fn renders(piece: Seq<char>, out: Seq<char>) -> bool {
    ||| out == piece
    ||| piece == seq!['{'] && out == seq!['\\', '{']
    ||| piece == seq!['\\', '/'] && out == seq!['/']
    ||| piece == seq!['\\', 'C'] && out == seq!['.']
    ||| is_octal_escape(piece) && out == hex(octal(piece.drop_first()))
    ||| exists|q: Seq<char>|
        (piece == seq!['\\', 'Q'] + q || piece == seq!['\\', 'Q'] + q + seq!['\\', 'E'])
            && #[trigger] escaped(q) == out
}

/// The pieces `ps`, one after the other.
pub open spec fn concat(ps: Seq<Seq<char>>) -> Seq<char>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        concat(ps.drop_last()) + ps.last()
    }
}

/// `out` is `pattern` rewritten piece by piece: the pieces `ps` make up the
/// pattern, and `os`, what the rewrite writes for each, the output.
pub open spec fn rewritten_by(
    ps: Seq<Seq<char>>,
    os: Seq<Seq<char>>,
    pattern: Seq<char>,
    out: Seq<char>,
) -> bool {
    &&& ps.len() == os.len()
    &&& concat(ps) == pattern
    &&& concat(os) == out
    &&& forall|k: int| 0 <= k < ps.len() ==> renders(#[trigger] ps[k], os[k])
}

/// `out` is `pattern` rewritten, piece by piece (`renders`): every character
/// of the pattern is kept, as itself, after a backslash, or as the code point
/// an octal escape names, but for `\Q`, `\E` and `\C`.
pub open spec fn rewrites(pattern: Seq<char>, out: Seq<char>) -> bool {
    exists|ps: Seq<Seq<char>>, os: Seq<Seq<char>>| #[trigger] rewritten_by(ps, os, pattern, out)
}

/// The empty pattern is the empty output.
proof fn lemma_rewrites_empty()
    ensures
        rewrites(Seq::empty(), Seq::empty()),
{
    let ps = Seq::<Seq<char>>::empty();
    assert(rewritten_by(ps, ps, Seq::empty(), Seq::empty()));
}

/// A rewritten pattern and one more piece, rendered.
proof fn lemma_rewrites_step(pattern: Seq<char>, out: Seq<char>, piece: Seq<char>, o: Seq<char>)
    requires
        rewrites(pattern, out),
        renders(piece, o),
    ensures
        rewrites(pattern + piece, out + o),
{
    let (ps, os) = choose|ps: Seq<Seq<char>>, os: Seq<Seq<char>>|
        #[trigger] rewritten_by(ps, os, pattern, out);
    let (ps2, os2) = (ps.push(piece), os.push(o));
    assert(ps2.drop_last() =~= ps);
    assert(os2.drop_last() =~= os);
    assert forall|k: int| 0 <= k < ps2.len() implies renders(#[trigger] ps2[k], os2[k]) by {
        if k < ps.len() {
            assert(ps2[k] == ps[k] && os2[k] == os[k]);
        }
    }
    assert(rewritten_by(ps2, os2, pattern + piece, out + o));
}

/// The rewrite of `chars[..i]` and the piece `chars[i..j]`, rendered as `o`.
proof fn lemma_piece(chars: Seq<char>, i: int, j: int, out: Seq<char>, o: Seq<char>)
    requires
        0 <= i <= j <= chars.len(),
        rewrites(chars.take(i), out),
        renders(chars.subrange(i, j), o),
    ensures
        rewrites(chars.take(j), out + o),
{
    lemma_rewrites_step(chars.take(i), out, chars.subrange(i, j), o);
    assert(chars.take(i) + chars.subrange(i, j) =~= chars.take(j));
}

/// The lower-case hex digit of `d`.
#[expect(clippy::cast_possible_truncation, reason = "`d < 16`")]
fn hex_digit_of(d: u32) -> (c: char)
    requires
        d < 16,
    ensures
        c == hex_digit(d as nat),
{
    let b: u8 = if d < 10 {
        48 + d as u8
    } else {
        87 + d as u8
    };
    b as char
}

/// Appends the hex digits of `v`.
fn push_hex_digits(out: &mut String, v: u32)
    ensures
        final(out)@ == old(out)@ + hex_digits(v as nat),
    decreases v,
{
    if v >= 16 {
        push_hex_digits(out, v / 16);
    }
    out.push(hex_digit_of(v % 16));
    proof {
        assert(out@ =~= old(out)@ + hex_digits(v as nat));
    };
}

/// Appends `\x{h}`, `v` in lower-case hex.
fn push_hex(out: &mut String, v: u32)
    ensures
        final(out)@ == old(out)@ + hex(v as nat),
{
    out.push('\\');
    out.push('x');
    out.push('{');
    push_hex_digits(out, v);
    out.push('}');
    assert(out@ =~= old(out)@ + hex(v as nat));
}

/// Whether every character of `chars[from..to]` is an ASCII digit.
fn all_digits(chars: &[char], from: usize, to: usize) -> bool
    requires
        to <= chars@.len(),
{
    let mut k = from;
    while k < to
        invariant
            to <= chars@.len(),
        decreases to - k,
    {
        if !chars[k].is_ascii_digit() {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether the `{` at `at` starts a repetition: a count, then a `}`, or a
/// count, a `,` and a count that may be empty (`{2}`, `{2,}`, `{2,5}`).
fn is_repetition(chars: &[char], at: usize) -> bool
    requires
        at < chars@.len(),
{
    let n = chars.len();
    let from = at + 1;
    let mut close = from;
    while close < n && chars[close] != '}'
        invariant
            from <= close <= n,
            n == chars@.len(),
        decreases n - close,
    {
        close += 1;
    }
    if close >= n {
        return false;
    }
    let mut comma = from;
    while comma < close && chars[comma] != ','
        invariant
            from <= comma <= close <= n,
            n == chars@.len(),
        decreases close - comma,
    {
        comma += 1;
    }
    if comma < close {
        comma > from && all_digits(chars, from, comma) && all_digits(chars, comma + 1, close)
    } else {
        close > from && all_digits(chars, from, close)
    }
}

/// Appends `chars[from..to]`, escaped.
fn push_escaped(out: &mut String, chars: &[char], from: usize, to: usize)
    requires
        from <= to <= chars@.len(),
    ensures
        final(out)@ == old(out)@ + escaped(chars@.subrange(from as int, to as int)),
{
    let mut k = from;
    while k < to
        invariant
            from <= k <= to <= chars@.len(),
            out@ == old(out)@ + escaped(chars@.subrange(from as int, k as int)),
        decreases to - k,
    {
        let c = chars[k];
        if is_meta(c) {
            out.push('\\');
        }
        out.push(c);
        k += 1;
        proof {
            let sub = chars@.subrange(from as int, k as int);
            assert(sub.drop_last() =~= chars@.subrange(from as int, k as int - 1));
            assert(sub.last() == c);
            assert(out@ =~= old(out)@ + escaped(sub));
        };
    }
}

/// The octal digits that follow the backslash at `at`, at most three.
fn octal_digits(chars: &[char], at: usize) -> (r: usize)
    requires
        at + 1 <= chars@.len(),
    ensures
        r <= 3,
        at + 1 + r <= chars@.len(),
        forall|k: int| at + 1 <= k < at + 1 + r ==> is_octal(#[trigger] chars@[k]),
        r < 3 && at + 1 + r < chars@.len() ==> !is_octal(chars@[at as int + 1 + r as int]),
{
    let n = chars.len();
    let mut r = 0;
    while r < 3 && at + 1 + r < n && chars[at + 1 + r] >= '0' && chars[at + 1 + r] <= '7'
        invariant
            r <= 3,
            at + 1 + r <= n,
            n == chars@.len(),
            forall|k: int| at + 1 <= k < at + 1 + r ==> is_octal(#[trigger] chars@[k]),
        decreases 3 - r,
    {
        r += 1;
    }
    r
}

/// The value of the `count` octal digits that follow the backslash at `at`.
fn octal_value(chars: &[char], at: usize, count: usize) -> (v: u32)
    requires
        count <= 3,
        at + 1 + count <= chars@.len(),
        forall|k: int| at + 1 <= k < at + 1 + count ==> is_octal(#[trigger] chars@[k]),
    ensures
        v as nat == octal(chars@.subrange(at as int + 1, at as int + 1 + count as int)),
        v < 512,
{
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "ghost: the proof reads `n`, a build erases it")
    )]
    let n = chars.len();
    let mut v: u32 = 0;
    let mut k = 0;
    while k < count
        invariant
            n == chars@.len(),
            k <= count <= 3,
            at + 1 + count <= chars@.len(),
            forall|j: int| at + 1 <= j < at + 1 + count ==> is_octal(#[trigger] chars@[j]),
            v as nat == octal(chars@.subrange(at as int + 1, at as int + 1 + k as int)),
            k == 0 ==> v == 0,
            k == 1 ==> v < 8,
            k == 2 ==> v < 64,
            k == 3 ==> v < 512,
        decreases count - k,
    {
        proof {
            assert(is_octal(chars@[(at + 1 + k) as int]));
        }
        let digit = chars[at + 1 + k] as u32 - 48;
        v = v * 8 + digit;
        k += 1;
        proof {
            let sub = chars@.subrange(at as int + 1, at as int + 1 + k as int);
            assert(sub.drop_last() =~= chars@.subrange(at as int + 1, at as int + k as int));
        };
    }
    v
}

/// The rewrite of the pattern `chars` into `out`, a character at a time: a
/// `{` that does not start a repetition is a literal in RE2 and must be
/// escaped here; RE2's octal escapes, `\Q…\E` quotes and any-byte `\C` are
/// written as `regex-syntax` reads them. Every step moves the cursor past
/// the piece it writes, so the scan ends, and no index leaves the pattern.
#[expect(clippy::too_many_lines, reason = "one branch per piece of RE2's syntax")]
fn rust_pattern(chars: &[char], out: &mut String)
    requires
        old(out)@ == Seq::<char>::empty(),
    ensures
        rewrites(chars@, final(out)@),
{
    let n = chars.len();
    let mut i = 0;
    let mut class = false;
    proof {
        lemma_rewrites_empty();
        assert(chars@.take(0) =~= Seq::<char>::empty());
    }
    while i < n
        invariant
            i <= n,
            n == chars@.len(),
            rewrites(chars@.take(i as int), out@),
        decreases n - i,
    {
        let c = chars[i];
        let ghost before = out@;
        if c == '\\' && i + 1 < n {
            let next = chars[i + 1];
            let digits = octal_digits(chars, i);
            if digits > 0 && (next == '0' || digits > 1) {
                let value = octal_value(chars, i, digits);
                push_hex(out, value);
                proof {
                    let piece = chars@.subrange(i as int, i as int + 1 + digits as int);
                    assert(piece.drop_first() =~= chars@.subrange(
                        i as int + 1,
                        i as int + 1 + digits as int,
                    ));
                    assert(piece[0] == '\\');
                    assert(piece[1] == chars@[i as int + 1]);
                    assert forall|k: int| 1 <= k < piece.len() implies is_octal(
                        #[trigger] piece[k],
                    ) by {
                        assert(piece[k] == chars@[i as int + k]);
                    }
                    assert(is_octal_escape(piece));
                    let o = hex(octal(piece.drop_first()));
                    assert(out@ =~= before + o);
                    lemma_piece(chars@, i as int, i as int + 1 + digits as int, before, o);
                }
                i += 1 + digits;
                continue ;
            }
            if next == 'Q' {
                // The quoted run ends at the first `\E`, or at the end.
                let mut k = i + 2;
                while n - k > 1 && !(chars[k] == '\\' && chars[k + 1] == 'E')
                    invariant
                        i + 2 <= k <= n,
                        n == chars@.len(),
                    decreases n - k,
                {
                    k += 1;
                }
                let found = n - k > 1;
                let quoted_end = if found { k } else { n };
                let end = if found { k + 2 } else { n };
                push_escaped(out, chars, i + 2, quoted_end);
                proof {
                    let piece = chars@.subrange(i as int, end as int);
                    let q = chars@.subrange(i as int + 2, quoted_end as int);
                    assert(chars@[i as int] == '\\');
                    assert(chars@[i as int + 1] == 'Q');
                    if found {
                        assert(chars@[k as int] == '\\' && chars@[k as int + 1] == 'E');
                        assert(piece =~= seq!['\\', 'Q'] + q + seq!['\\', 'E']);
                    } else {
                        assert(piece =~= seq!['\\', 'Q'] + q);
                    }
                    let o = escaped(q);
                    assert(out@ =~= before + o);
                    assert(renders(piece, o));
                    lemma_piece(chars@, i as int, end as int, before, o);
                }
                i = end;
                continue ;
            }
            if next == 'C' {
                out.push('.');
                proof {
                    let piece = chars@.subrange(i as int, i as int + 2);
                    assert(piece =~= seq!['\\', 'C']);
                    assert(out@ =~= before + seq!['.']);
                    lemma_piece(chars@, i as int, i as int + 2, before, seq!['.']);
                }
                i += 2;
                continue ;
            }
            if next == '/' {
                // `\/` is a literal slash in a YARA-L regex literal.
                out.push('/');
                proof {
                    let piece = chars@.subrange(i as int, i as int + 2);
                    assert(piece =~= seq!['\\', '/']);
                    assert(out@ =~= before + seq!['/']);
                    lemma_piece(chars@, i as int, i as int + 2, before, seq!['/']);
                }
                i += 2;
                continue ;
            }
            out.push('\\');
            out.push(next);
            proof {
                let piece = chars@.subrange(i as int, i as int + 2);
                assert(piece =~= seq!['\\', next]);
                assert(out@ =~= before + piece);
                lemma_piece(chars@, i as int, i as int + 2, before, piece);
            }
            i += 2;
            continue ;
        }
        if c == '[' {
            class = true;
        } else if c == ']' {
            class = false;
        } else if c == '{' && !class && !is_repetition(chars, i) {
            out.push('\\');
            out.push('{');
            proof {
                let piece = chars@.subrange(i as int, i as int + 1);
                assert(piece =~= seq!['{']);
                assert(out@ =~= before + seq!['\\', '{']);
                lemma_piece(chars@, i as int, i as int + 1, before, seq!['\\', '{']);
            }
            i += 1;
            continue ;
        }
        out.push(c);
        proof {
            let piece = chars@.subrange(i as int, i as int + 1);
            assert(piece =~= seq![c]);
            assert(out@ =~= before + piece);
            lemma_piece(chars@, i as int, i as int + 1, before, piece);
        }
        i += 1;
    }
    proof {
        assert(chars@.take(n as int) =~= chars@);
    };
}

} // verus!

/// An RE2 pattern as Rust's `regex-syntax` reads it: a `{` that does not
/// start a repetition is a literal in RE2 and must be escaped here
/// (`rust_pattern`, proved: it steps a character at a time).
///
/// The characters go through one buffer per thread, so a pattern costs the
/// output's allocation alone, as the byte rewrite before the proof did.
fn as_rust_pattern(pattern: &str) -> String {
    thread_local! {
        static CHARS: std::cell::RefCell<Vec<char>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let mut out = String::with_capacity(pattern.len() + 4);
    CHARS.with(|chars| {
        let mut chars = chars.borrow_mut();
        chars.clear();
        chars.extend(pattern.chars());
        rust_pattern(&chars, &mut out);
    });
    out
}

/// Why RE2 refuses `pattern`, if it does.
pub(crate) fn regex_problem(pattern: &str) -> Option<String> {
    let rust = as_rust_pattern(pattern);
    regex_syntax::ParserBuilder::new()
        .build()
        .parse(&rust)
        .err()
        .map(|e| {
            let text = e.to_string();
            text.lines()
                .rev()
                .find(|l| l.starts_with("error:"))
                .map_or(text.clone(), |l| {
                    l.trim_start_matches("error:").trim().to_string()
                })
        })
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
