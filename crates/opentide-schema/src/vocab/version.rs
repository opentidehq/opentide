//! Vocabulary versions and contracts (RFC 0003): `M.m`, and `field::M.m`.
//!
//! Proved with Verus (#2650, `.agents/skills/verus/SKILL.md`), over integers
//! and bytes:
//!
//! - `Version` orders by number, major then minor (`1.10` after `1.9`): its
//!   `Ord` is stated as `cmp_spec`.
//! - [`parse_version`] reads exactly a number, or a number, a `.` and a
//!   number (ASCII digits within `u32`), and reads back every version as
//!   `Display` writes it: `parsed(written(v)) == Some(v)`, `lemma_round_trip`.
//! - [`Version::admits`] is `added ≤ pin < removed`, and [`Version::newest`]
//!   is the greatest of its versions.

use std::cmp::Ordering;
use std::fmt;
use std::str::FromStr;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{OrdSpecImpl, PartialOrdSpecImpl};

use super::VocabError;

/// A vocabulary version, `major.minor`. Minor versions are cumulative: an entry
/// added in `1.1` is part of `1.2`, and of no `2.x` unless it is still there.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Version {
    /// The major version.
    pub major: u32,
    /// The minor version.
    pub minor: u32,
}

#[verus_verify]
impl Version {
    /// `major.minor`.
    #[verus_spec(r => ensures r == (Self { major, minor }))]
    pub const fn new(major: u32, minor: u32) -> Self {
        Self { major, minor }
    }
}

#[verus_verify]
impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[verus_verify]
impl Ord for Version {
    /// The major versions, then the minor ones, each as a number.
    fn cmp(&self, other: &Self) -> Ordering {
        match self.major.cmp(&other.major) {
            Ordering::Equal => self.minor.cmp(&other.minor),
            order => order,
        }
    }
}

/// The longest text `Display` writes: ten digits, `.`, ten digits.
#[verus_verify]
pub const WRITTEN_MAX: usize = 21;

/// Writes the digits of `n` into `buffer`, ending before `end`: where they
/// start. Nothing at or after `end` changes.
#[verus_spec(start =>
    requires
        10 <= end <= WRITTEN_MAX,
    ensures
        end - 10 <= start < end,
        final(buffer)@.subrange(start as int, end as int) == digits_of(n as nat),
        final(buffer)@.subrange(end as int, WRITTEN_MAX as int) == old(buffer)@.subrange(
            end as int,
            WRITTEN_MAX as int,
        ),
)]
fn put_digits(buffer: &mut [u8; WRITTEN_MAX], end: usize, n: u32) -> usize {
    proof! {
        reveal_with_fuel(pow10, 11);
        assert(pow10(10) == 10_000_000_000);
    }
    proof_decl! { let ghost tail = buffer@.subrange(end as int, WRITTEN_MAX as int); }
    let mut at = end;
    let mut m = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            10 <= end <= WRITTEN_MAX,
            end - 10 <= at <= end,
            buffer@.len() == WRITTEN_MAX,
            at == end ==> m == n,
            at < end ==> m > 0,
            (m as nat) < pow10((at - (end - 10)) as nat),
            digits_of(n as nat) == digits_of(m as nat) + buffer@.subrange(at as int, end as int),
            buffer@.subrange(end as int, WRITTEN_MAX as int) == tail,
            tail == old(buffer)@.subrange(end as int, WRITTEN_MAX as int),
        decreases at,
    ))]
    loop {
        proof! {
            if at == end - 10 {
                assert(pow10(0) == 1);
            }
        }
        proof_decl! { let ghost before = buffer@; }
        let digit = (m % 10) as u8 + b'0';
        at -= 1;
        buffer[at] = digit;
        proof! {
            assert(buffer@.subrange(at as int, end as int) =~= seq![digit] + before.subrange(
                at + 1,
                end as int,
            ));
            assert(buffer@.subrange(end as int, WRITTEN_MAX as int) =~= before.subrange(
                end as int,
                WRITTEN_MAX as int,
            ));
            let k = (at + 1 - (end - 10)) as nat;
            assert((m / 10) as nat * 10 < pow10(k)) by (nonlinear_arith)
                requires
                    (m as nat) < pow10(k),
            ;
            assert(pow10(k) == 10 * pow10((k - 1) as nat));
            assert(((m / 10) as nat) < pow10((k - 1) as nat)) by (nonlinear_arith)
                requires
                    (m / 10) as nat * 10 < 10 * pow10((k - 1) as nat),
            ;
            if m >= 10 {
                assert(digits_of(m as nat) == digits_of((m / 10) as nat).push(digit));
                assert(digits_of(m as nat) + before.subrange(at + 1, end as int) =~= digits_of(
                    (m / 10) as nat,
                ) + buffer@.subrange(at as int, end as int));
            } else {
                assert(digits_of(m as nat) == seq![digit]);
            }
        }
        m /= 10;
        if m == 0 {
            proof! {
                assert(digits_of(0) == seq![0x30u8]);
            }
            return at;
        }
    }
}

/// Writes `version` into `buffer` as `Display` writes it, `written`: where
/// the text starts. Proved, so `Display` writes what `parse_version` reads
/// back (`lemma_round_trip`).
#[verus_spec(start =>
    ensures
        start < WRITTEN_MAX,
        final(buffer)@.subrange(start as int, WRITTEN_MAX as int) == written(version),
)]
pub fn write_version(version: Version, buffer: &mut [u8; WRITTEN_MAX]) -> usize {
    let dot = put_digits(buffer, WRITTEN_MAX, version.minor);
    proof_decl! { let ghost minor = buffer@.subrange(dot as int, WRITTEN_MAX as int); }
    buffer[dot - 1] = b'.';
    proof_decl! { let ghost after_dot = buffer@; }
    proof! { assert(after_dot.subrange(dot as int, WRITTEN_MAX as int) =~= minor); }
    let start = put_digits(buffer, dot - 1, version.major);
    proof! {
        let all = buffer@.subrange(start as int, WRITTEN_MAX as int);
        let rest = buffer@.subrange((dot - 1) as int, WRITTEN_MAX as int);
        assert(rest =~= after_dot.subrange((dot - 1) as int, WRITTEN_MAX as int));
        assert(rest =~= seq![0x2Eu8] + minor);
        assert(all =~= buffer@.subrange(start as int, (dot - 1) as int) + rest);
    }
    start
}

/// The text a `write_version` left in `buffer` from `start`.
#[verus_spec(r =>
    requires
        start <= WRITTEN_MAX,
    ensures
        r@ == buffer@.subrange(start as int, WRITTEN_MAX as int),
)]
pub fn written_text(buffer: &[u8; WRITTEN_MAX], start: usize) -> &[u8] {
    vstd::slice::slice_subrange(buffer.as_slice(), start, WRITTEN_MAX)
}

/// The number the ASCII digits of `text[start..end]` write, when they are
/// one digit or more and it fits in a `u32`.
#[expect(
    clippy::question_mark,
    reason = "the proof block sits in the else branch of the `let`"
)]
#[verus_spec(r =>
    requires
        start <= end <= text@.len(),
    ensures
        r == number_of(text@.subrange(start as int, end as int)),
)]
fn number(text: &[u8], start: usize, end: usize) -> Option<u32> {
    proof_decl! { let ghost digits = text@.subrange(start as int, end as int); }
    if start == end {
        return None;
    }
    let mut value: u32 = 0;
    let mut k = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start < end <= text@.len(),
            start <= k <= end,
            digits == text@.subrange(start as int, end as int),
            forall|j: int| 0 <= j < k - start ==> is_digit(#[trigger] digits[j]),
            value == decimal(digits.take(k - start)),
        decreases end - k,
    ))]
    while k < end {
        let b = text[k];
        let d = match b {
            b'0'..=b'9' => b - b'0',
            _ => {
                proof! { assert(!is_digit(digits[k - start])); }
                return None;
            }
        };
        proof! {
            assert(digits.take(k - start + 1).drop_last() == digits.take(k - start));
        }
        let Some(next) = value.checked_mul(10) else {
            proof! { lemma_too_large(digits, (k - start + 1) as int); }
            return None;
        };
        let Some(next) = next.checked_add(u32::from(d)) else {
            proof! { lemma_too_large(digits, (k - start + 1) as int); }
            return None;
        };
        value = next;
        k += 1;
    }
    proof! { assert(digits.take(digits.len() as int) == digits); }
    Some(value)
}

/// The version `text` writes, as `parsed` reads it: a number, or a number,
/// a `.` and a number, each ASCII digits within `u32`. No blank, sign or
/// other byte.
#[verus_spec(r => ensures r == parsed(text@))]
pub fn parse_version(text: &[u8]) -> Option<Version> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= text@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] text@[j] != 0x2E,
        decreases text.len() - i,
    ))]
    while i < text.len() {
        if text[i] == b'.' {
            proof! {
                assert(first_dot(text@, i as int));
                let k = choose|k: int| first_dot(text@, k);
                assert(k == i) by {
                    if k < i {
                        assert(text@[k] != 0x2E);
                    } else if k > i {
                        assert(text@[i as int] != 0x2E);
                    }
                }
                assert(text@.take(i as int) == text@.subrange(0, i as int));
                assert(text@.skip(i + 1) == text@.subrange(i + 1, text@.len() as int));
            }
            let major = number(text, 0, i);
            let minor = number(text, i + 1, text.len());
            return match (major, minor) {
                (Some(major), Some(minor)) => Some(Version { major, minor }),
                _ => None,
            };
        }
        i += 1;
    }
    proof! { assert(text@.subrange(0, text@.len() as int) == text@); }
    let major = number(text, 0, text.len())?;
    Some(Version { major, minor: 0 })
}

/// The number ASCII digits write: one digit or more, within `u32`, and no
/// other byte (no sign, blank or `_`).
#[verus_spec(r => ensures r == number_of(digits@))]
pub fn parse_number(digits: &[u8]) -> Option<u32> {
    proof! { assert(digits@.subrange(0, digits@.len() as int) == digits@); }
    number(digits, 0, digits.len())
}

#[verus_verify]
impl Version {
    /// Whether a vocabulary pinned at this version holds an entry added at
    /// `added`, and removed at `removed` if ever: `added ≤ pin < removed`.
    #[verus_spec(r =>
        ensures
            r == (added.key() <= self.key() && match removed {
                Some(removed) => self.key() < removed.key(),
                None => true,
            }),
    )]
    pub fn admits(self, added: Version, removed: Option<Version>) -> bool {
        added <= self
            && match removed {
                Some(removed) => removed > self,
                None => true,
            }
    }

    /// The newest of `versions`, `None` for none.
    #[verus_spec(r =>
        ensures
            versions@.len() == 0 <==> r is None,
            r matches Some(v) ==> versions@.contains(v)
                && forall|i: int| 0 <= i < versions@.len() ==> #[trigger] versions@[i].key() <= v.key(),
    )]
    pub fn newest(versions: &[Version]) -> Option<Version> {
        if versions.is_empty() {
            return None;
        }
        let mut best = versions[0];
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 < versions@.len(),
                1 <= i <= versions@.len(),
                versions@.contains(best),
                forall|j: int| 0 <= j < i ==> #[trigger] versions@[j].key() <= best.key(),
            decreases versions.len() - i,
        ))]
        while i < versions.len() {
            if versions[i] > best {
                best = versions[i];
            }
            i += 1;
        }
        Some(best)
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Version {
    /// The version as one number: major, then minor, so the order of
    /// versions is the order of their keys.
    pub open spec fn key(self) -> int {
        self.major * 0x1_0000_0000 + self.minor
    }
}

/// Two versions with one key are one version: the key orders versions and
/// nothing else.
pub proof fn lemma_key_identifies(a: Version, b: Version)
    requires
        a.key() == b.key(),
    ensures
        a == b,
{
    let (am, an, bm, bn) = (a.major as int, a.minor as int, b.major as int, b.minor as int);
    assert(am == bm) by (nonlinear_arith)
        requires
            am * 0x1_0000_0000 + an == bm * 0x1_0000_0000 + bn,
            0 <= an < 0x1_0000_0000,
            0 <= bn < 0x1_0000_0000,
            0 <= am,
            0 <= bm,
    ;
}

/// How `a` and `b` order: by their keys, so by number, the major versions
/// and then the minor ones.
pub open spec fn order(a: Version, b: Version) -> Ordering {
    if a.key() < b.key() {
        Ordering::Less
    } else if a.key() > b.key() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

// The order's specification: erased with the ghost code from a normal build.
#[cfg(verus_keep_ghost)]
impl PartialOrdSpecImpl for Version {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(order(*self, *other))
    }
}

#[cfg(verus_keep_ghost)]
impl OrdSpecImpl for Version {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    /// By number: the major versions, then the minor ones.
    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        order(*self, *other)
    }
}

/// Whether `b` is an ASCII digit.
pub open spec fn is_digit(b: u8) -> bool {
    0x30 <= b <= 0x39
}

/// The number ASCII digits write, most significant first: a left fold.
pub open spec fn decimal(digits: Seq<u8>) -> nat
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        decimal(digits.drop_last()) * 10 + (digits.last() - 0x30) as nat
    }
}

/// The number `digits` write when they are one ASCII digit or more and it
/// fits in a `u32`; `None` otherwise.
pub open spec fn number_of(digits: Seq<u8>) -> Option<u32> {
    if digits.len() > 0 && (forall|i: int| 0 <= i < digits.len() ==> is_digit(#[trigger] digits[i]))
        && decimal(digits) <= u32::MAX {
        Some(decimal(digits) as u32)
    } else {
        None
    }
}

/// The decimal digits of `n`, without a leading zero.
pub open spec fn digits_of(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(n + 0x30) as u8]
    } else {
        digits_of(n / 10).push((n % 10 + 0x30) as u8)
    }
}

/// `major.minor`, as `Display` writes a version.
pub open spec fn written(version: Version) -> Seq<u8> {
    digits_of(version.major as nat) + seq![0x2Eu8] + digits_of(version.minor as nat)
}

/// `10` to the power `k`.
pub open spec fn pow10(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        10 * pow10((k - 1) as nat)
    }
}

/// Whether `i` is where the first `.` of `text` is.
pub open spec fn first_dot(text: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < text.len()
    &&& text[i] == 0x2E
    &&& forall|j: int| 0 <= j < i ==> #[trigger] text[j] != 0x2E
}

/// The version `text` writes: the numbers before and after its first `.`,
/// or one number, minor `0`; `None` for anything else.
pub open spec fn parsed(text: Seq<u8>) -> Option<Version> {
    if exists|i: int| first_dot(text, i) {
        let i = choose|i: int| first_dot(text, i);
        match (number_of(text.take(i)), number_of(text.skip(i + 1))) {
            (Some(major), Some(minor)) => Some(Version { major, minor }),
            _ => None,
        }
    } else {
        match number_of(text) {
            Some(major) => Some(Version { major, minor: 0 }),
            None => None,
        }
    }
}

/// Digits read as far as `k`, a prefix of all of them, are at most their
/// number.
proof fn lemma_prefix_at_most(digits: Seq<u8>, k: int)
    requires
        0 <= k <= digits.len(),
    ensures
        decimal(digits.take(k)) <= decimal(digits),
    decreases digits.len(),
{
    if k < digits.len() {
        assert(digits.drop_last().take(k) == digits.take(k));
        lemma_prefix_at_most(digits.drop_last(), k);
    } else {
        assert(digits.take(k) == digits);
    }
}

/// The digits of `n` are digits, and write `n`.
proof fn lemma_digits_of(n: nat)
    ensures
        digits_of(n).len() > 0,
        forall|i: int| 0 <= i < digits_of(n).len() ==> is_digit(#[trigger] digits_of(n)[i]),
        decimal(digits_of(n)) == n,
    decreases n,
{
    if n >= 10 {
        lemma_digits_of(n / 10);
        let d = digits_of(n);
        assert(d.drop_last() == digits_of(n / 10));
        assert(d.last() == (n % 10 + 0x30) as u8);
        assert((n / 10) * 10 + n % 10 == n) by (nonlinear_arith);
        assert forall|i: int| 0 <= i < d.len() implies is_digit(#[trigger] d[i]) by {
            if i < d.len() - 1 {
                assert(d[i] == digits_of(n / 10)[i]);
            }
        }
    } else {
        let d = digits_of(n);
        assert(d.drop_last() =~= Seq::<u8>::empty());
        assert(decimal(d.drop_last()) == 0);
    }
}

/// Every version reads back from what `Display` writes.
pub proof fn lemma_round_trip(version: Version)
    ensures
        parsed(written(version)) == Some(version),
{
    let major = digits_of(version.major as nat);
    let minor = digits_of(version.minor as nat);
    lemma_digits_of(version.major as nat);
    lemma_digits_of(version.minor as nat);
    let text = written(version);
    let i = major.len() as int;
    assert(text[i] == 0x2E);
    assert forall|j: int| 0 <= j < i implies #[trigger] text[j] != 0x2E by {
        assert(text[j] == major[j]);
        assert(is_digit(major[j]));
    }
    assert(first_dot(text, i));
    let k = choose|k: int| first_dot(text, k);
    assert(k == i) by {
        if k < i {
            assert(text[k] == major[k]);
            assert(is_digit(major[k]));
        } else if k > i {
            assert(text[i] != 0x2E);
        }
    }
    assert(text.take(i) == major);
    assert(text.skip(i + 1) == minor);
}

/// A prefix past `u32::MAX` leaves no number.
proof fn lemma_too_large(digits: Seq<u8>, k: int)
    requires
        0 < k <= digits.len(),
        decimal(digits.take(k)) > u32::MAX,
    ensures
        number_of(digits) is None,
{
    if forall|i: int| 0 <= i < digits.len() ==> is_digit(#[trigger] digits[i]) {
        lemma_prefix_at_most(digits, k);
    }
}

} // verus!

impl FromStr for Version {
    type Err = VocabError;

    /// `M.m`, or `M` for `M.0`, each part decimal digits around optional
    /// whitespace. A text of digits and a `.` alone, as `Display` writes a
    /// version, is read by [`parse_version`], whose reading is proved.
    fn from_str(text: &str) -> Result<Self, VocabError> {
        if let Some(version) = parse_version(text.as_bytes()) {
            return Ok(version);
        }
        let invalid = || VocabError::InvalidVersion(text.to_owned());
        let number = |part: &str| parse_number(part.trim().as_bytes()).ok_or_else(invalid);
        match text.split_once('.') {
            Some((major, minor)) => Ok(Self::new(number(major)?, number(minor)?)),
            None => Ok(Self::new(number(text)?, 0)),
        }
    }
}

impl fmt::Display for Version {
    /// `major.minor`: the bytes `write_version` is proved to write
    /// (`written`), which `parse_version` is proved to read back. The text
    /// is ASCII digits and a `.`, so it is UTF-8; passing it to the
    /// formatter is the one step outside the proof.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut buffer = [0; WRITTEN_MAX];
        let start = write_version(*self, &mut buffer);
        match std::str::from_utf8(written_text(&buffer, start)) {
            Ok(text) => f.write_str(text),
            Err(_) => Err(fmt::Error),
        }
    }
}

/// A vocabulary contract, `field::M.m`: the vocabulary a field draws from and
/// the version it is held to.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Contract {
    /// The vocabulary's field name (`tlp`, `att&ck`).
    pub field: String,
    /// The version the field is held to (`M.m` in `field::M.m`).
    pub version: Version,
}

impl FromStr for Contract {
    type Err = VocabError;

    fn from_str(text: &str) -> Result<Self, VocabError> {
        let (field, version) = text
            .split_once("::")
            .ok_or_else(|| VocabError::InvalidContract(text.to_owned()))?;
        let field = field.trim();
        let version = version.trim();
        if field.is_empty() || version.is_empty() {
            return Err(VocabError::InvalidContract(text.to_owned()));
        }
        Ok(Self {
            field: field.to_owned(),
            version: version
                .parse()
                .map_err(|_| VocabError::InvalidContract(text.to_owned()))?,
        })
    }
}

impl fmt::Display for Contract {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.field, self.version)
    }
}

/// A field's vocabulary reference, as a schema's `tide.vocab` names it: a
/// contract (`tlp::1.0`), or a bare field name (`objective`) for every entry.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VocabRef {
    /// The vocabulary's field name.
    pub field: String,
    /// The pinned version, if any.
    pub pin: Option<Version>,
}

impl FromStr for VocabRef {
    type Err = VocabError;

    fn from_str(text: &str) -> Result<Self, VocabError> {
        if text.contains("::") {
            let contract: Contract = text.parse()?;
            Ok(Self {
                field: contract.field,
                pin: Some(contract.version),
            })
        } else {
            Ok(Self {
                field: text.to_owned(),
                pin: None,
            })
        }
    }
}

impl From<Contract> for VocabRef {
    fn from(contract: Contract) -> Self {
        Self {
            field: contract.field,
            pin: Some(contract.version),
        }
    }
}

impl fmt::Display for VocabRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.pin {
            Some(pin) => write!(f, "{}::{pin}", self.field),
            None => f.write_str(&self.field),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_parse_and_order() {
        assert_eq!("1.2".parse::<Version>().unwrap(), Version::new(1, 2));
        assert_eq!("2".parse::<Version>().unwrap(), Version::new(2, 0));
        assert_eq!(" 1 . 10 ".parse::<Version>().unwrap(), Version::new(1, 10));
        assert!(Version::new(1, 10) > Version::new(1, 9));
        assert!(Version::new(2, 0) > Version::new(1, 99));
        // #1614: a sign is not a digit, though `u32` would read `+1`.
        for bad in [
            "", "x", "1.", ".1", "1.2.3", "-1.0", "1.a", "+1.0", "1.+2", "+3",
        ] {
            assert!(bad.parse::<Version>().is_err(), "{bad}");
        }
        assert_eq!(Version::new(1, 0).to_string(), "1.0");
    }

    /// The proved readers agree with `Display` and with `u32`'s own
    /// reading: every version reads back from what it writes, and a version
    /// number is ASCII digits within `u32`, leading zeros allowed.
    #[test]
    fn versions_read_back_from_what_they_write() {
        for major in [0, 1, 9, 10, 99, 100, 1_000_000_000, 4_294_967_295] {
            for minor in [0, 1, 9, 10, 4_294_967_295] {
                let version = Version::new(major, minor);
                let text = version.to_string();
                assert_eq!(text, format!("{major}.{minor}"));
                assert_eq!(parse_version(text.as_bytes()), Some(version), "{text}");
                assert_eq!(text.parse::<Version>().unwrap(), version);
            }
        }
        for (text, expected) in [
            ("0", Some(0)),
            ("007", Some(7)),
            ("4294967295", Some(u32::MAX)),
            ("4294967296", None),
            ("99999999999", None),
            ("", None),
            ("+1", None),
            ("1_0", None),
            (" 1", None),
            ("٣", None),
        ] {
            assert_eq!(parse_number(text.as_bytes()), expected, "{text}");
        }
        assert_eq!(parse_version(b"1.2.3"), None);
        assert_eq!(parse_version(b"1"), Some(Version::new(1, 0)));
        assert_eq!(parse_version(b" 1.2"), None);
        assert_eq!(" 1.2".parse::<Version>().unwrap(), Version::new(1, 2));
    }

    #[test]
    fn newest_and_admits_order_by_number() {
        let versions = [Version::new(1, 9), Version::new(1, 10), Version::new(0, 99)];
        assert_eq!(Version::newest(&versions), Some(Version::new(1, 10)));
        assert_eq!(Version::newest(&[]), None);
        let pin = Version::new(1, 10);
        assert!(pin.admits(Version::new(1, 9), None));
        assert!(pin.admits(Version::new(1, 10), Some(Version::new(2, 0))));
        assert!(!pin.admits(Version::new(1, 11), None));
        assert!(!pin.admits(Version::new(1, 0), Some(Version::new(1, 10))));
    }

    #[test]
    fn contracts_parse() {
        let contract: Contract = "att&ck::1.2".parse().unwrap();
        assert_eq!(contract.field, "att&ck");
        assert_eq!(contract.version, Version::new(1, 2));
        assert_eq!(contract.to_string(), "att&ck::1.2");
        assert_eq!(
            " tlp :: 1 ".parse::<Contract>().unwrap().to_string(),
            "tlp::1.0"
        );
        for bad in ["tlp", "::1.0", "tlp::", "tlp::one"] {
            assert!(bad.parse::<Contract>().is_err(), "{bad}");
        }
    }

    #[test]
    fn references_with_and_without_a_pin() {
        let pinned: VocabRef = "tlp::1.0".parse().unwrap();
        assert_eq!(pinned.pin, Some(Version::new(1, 0)));
        let bare: VocabRef = "objective".parse().unwrap();
        assert_eq!(bare.pin, None);
        assert_eq!(bare.to_string(), "objective");
        assert_eq!(pinned.to_string(), "tlp::1.0");
    }
}
