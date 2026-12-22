//! UUIDs: how every crate reads, writes and recognises one (#1938).
//!
//! One rule:
//!
//! - **Reading** ([`parse`], [`canonical`]) accepts what the deployment states
//!   and the rule files opentide reads were written with: surrounding white
//!   space is dropped, `urn:` and `uuid:` and enclosing braces are dropped,
//!   hyphens are ignored, and the 32 hex digits may be in either case. Every
//!   version and variant is a UUID. The signs (`+`), underscores, `0x` and
//!   inner blanks that a plain hexadecimal-integer reader would also take are
//!   refused, as `deploy` always refused them.
//! - **Writing** ([`canonical`]) is lower case, hyphenated `8-4-4-4-12`.
//! - **Recognising a value as written** is stricter, where the place asks
//!   for it: [`is_hyphenated`] is the `8-4-4-4-12` form in either case (what
//!   `new` and completion offer), [`is_canonical`] that form in lower case (a
//!   UUID `share` copies into an event as it is written), [`is_v4`] the
//!   hyphenated form of a version 4 UUID (a Tide object's `metadata.uuid`
//!   other than a rule's), and [`is_versioned`] the hyphenated form of a UUID
//!   of any version from 1 to 8 (a rule's `metadata.uuid`, which may be the id
//!   it was imported with, and what the MCP server's `search` reads as an
//!   object's id).
//! - **Finding** UUIDs in text ([`PATTERN`], [`finder`]) matches the
//!   hyphenated form in either case.
//!
//! Reading, writing and recognising are proved with Verus (#2623,
//! `docs/internal/proofs.md`) against plain specifications of the rule:
//! `digits`, `canonical_of`, `shaped`. A canonical form is its own
//! canonical form (`lemma_canonical_idempotent`), and two spellings name
//! the same UUID exactly when their canonical forms are equal
//! (`lemma_same_uuid`). The [`uuid`] crate holds the 16 bytes the proved
//! kernels compute.

use std::sync::OnceLock;

use regex::Regex;
pub use uuid::Uuid;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use crate::text::hex_digit;
use crate::text::hex_digit_exec;
#[cfg(verus_keep_ghost)]
use crate::yara::hex_value;

/// The hyphenated form, in either case, unanchored: what highlighting, the
/// outline, inlay hints and the editor's links find in text. Its text is part
/// of the generated TextMate grammars.
pub const PATTERN: &str =
    "[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}";

/// [`PATTERN`], compiled once.
#[expect(
    clippy::expect_used,
    reason = "a literal pattern, compiled once: an invalid one fails every test"
)]
pub fn finder() -> &'static Regex {
    static FINDER: OnceLock<Regex> = OnceLock::new();
    FINDER.get_or_init(|| Regex::new(PATTERN).expect("the UUID pattern compiles"))
}

/// `text` as chars.
#[verus_spec(v => ensures v@ == text@)]
fn chars_of(text: &str) -> Vec<char> {
    proof_decl! { let ghost t = text@; }
    let mut v: Vec<char> = Vec::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            v@ == t.take(i),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! { assert(t.take(i) =~= t); }
            return v;
        };
        v.push(c);
        proof! {
            assert(t.take(i + 1) =~= t.take(i).push(c));
            i = i + 1;
        };
    }
}

/// `is_white_space`, the table `char::is_whitespace` reads.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == is_white_space(c))]
fn white_space(c: char) -> bool {
    let v = c as u32;
    (9 <= v && v <= 13)
        || v == 32
        || v == 0x85
        || v == 0xA0
        || v == 0x1680
        || (0x2000 <= v && v <= 0x200A)
        || v == 0x2028
        || v == 0x2029
        || v == 0x202F
        || v == 0x205F
        || v == 0x3000
}

/// `trimmed`.
#[verus_spec(r => ensures r == trimmed(c, braces))]
fn is_trimmed(c: char, braces: bool) -> bool {
    if braces {
        c == '{' || c == '}'
    } else {
        white_space(c)
    }
}

/// `trim` of `v`, as a range of it.
#[verus_spec(r =>
    ensures
        r.0 <= r.1 <= v@.len(),
        v@.subrange(r.0 as int, r.1 as int) == trim(v@, braces),
)]
fn trim_range(v: &[char], braces: bool) -> (usize, usize) {
    let n = v.len();
    let mut a = 0;
    proof! { assert(v@.skip(0) =~= v@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == v@.len(),
            a <= n,
            trim_start(v@, braces) == trim_start(v@.skip(a as int), braces),
        decreases n - a,
    ))]
    while a < n && is_trimmed(v[a], braces) {
        proof_decl! { let ghost rest = v@.skip(a as int); }
        proof! { assert(rest[0] == v@[a as int]); }
        proof! { assert(rest.drop_first() =~= v@.skip(a + 1)); }
        a += 1;
    }
    proof_decl! { let ghost s = v@.skip(a as int); }
    proof! {
        if a < n {
            assert(s[0] == v@[a as int]);
        } else {
            assert(s.len() == 0);
        }
    }
    proof! { assert(trim_start(s, braces) == s); }
    let mut b = n;
    proof! { assert(s.take(n - a) =~= s); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == v@.len(),
            s == v@.skip(a as int),
            a <= b <= n,
            trim_end(s, braces) == trim_end(s.take(b - a), braces),
        decreases b,
    ))]
    while b > a && is_trimmed(v[b - 1], braces) {
        proof_decl! { let ghost head = s.take(b - a); }
        proof! { assert(head.last() == v@[b - 1]); }
        proof! { assert(head.drop_last() =~= s.take(b - 1 - a)); }
        b -= 1;
    }
    proof_decl! { let ghost head = s.take(b - a); }
    proof! {
        if b > a {
            assert(head.last() == v@[b - 1]);
        } else {
            assert(head.len() == 0);
        }
    }
    proof! { assert(trim_end(head, braces) == head); }
    proof! { assert(head =~= v@.subrange(a as int, b as int)); }
    (a, b)
}

/// `v[from..to]` without each `pat` in it (`without`).
#[verus_spec(out =>
    requires
        from <= to <= v@.len(),
        pat@.len() > 0,
    ensures
        out@ == without(v@.subrange(from as int, to as int), pat@),
)]
fn drop_all(v: &[char], from: usize, to: usize, pat: &[char]) -> Vec<char> {
    proof_decl! { let ghost whole = without(v@.subrange(from as int, to as int), pat@); }
    let plen = pat.len();
    let mut out: Vec<char> = Vec::new();
    let mut i = from;
    proof! { assert(v@.subrange(from as int, to as int) =~= v@.subrange(i as int, to as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= v@.len(),
            plen == pat@.len() > 0,
            out@ + without(v@.subrange(i as int, to as int), pat@) == whole,
        decreases to - i,
    ))]
    while i < to {
        proof_decl! { let ghost s = v@.subrange(i as int, to as int); }
        let mut matched = plen <= to - i;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= i < to <= v@.len(),
                s == v@.subrange(i as int, to as int),
                plen == pat@.len(),
                k <= plen,
                matched ==> plen <= to - i,
                matched ==> forall|m: int| 0 <= m < k ==> v@[i + m] == pat@[m],
                !matched ==> s.take(plen as int) != pat@ || plen > to - i,
            decreases plen - k,
        ))]
        while matched && k < plen {
            if v[i + k] != pat[k] {
                proof! { assert(s.take(plen as int)[k as int] != pat@[k as int]); }
                matched = false;
            }
            k += 1;
        }
        if matched {
            proof! { assert(s.take(plen as int) =~= pat@); }
            proof! { assert(s.skip(plen as int) =~= v@.subrange(i + plen, to as int)); }
            i += plen;
        } else {
            let c = v[i];
            proof! { assert(s.skip(1) =~= v@.subrange(i + 1, to as int)); }
            proof! {
                assert(out@.push(c) + without(s.skip(1), pat@) =~= out@ + (seq![c] + without(
                    s.skip(1),
                    pat@,
                )));
            }
            out.push(c);
            i += 1;
        }
    }
    proof! { assert(v@.subrange(i as int, to as int) =~= Seq::<char>::empty()); }
    proof! { assert(out@ + Seq::<char>::empty() =~= out@); }
    out
}

/// The value of the hex digit `c`, in either case or, with `lower`, in lower
/// case only.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a hex digit's value is below 16"
)]
#[verus_spec(r =>
    ensures
        r is Some == (hex_value(c) is Some && (lower ==> !('A' <= c && c <= 'F'))),
        r is Some ==> r == hex_value(c) && r->Some_0 < 16,
)]
fn nibble(c: char, lower: bool) -> Option<u8> {
    if '0' <= c && c <= '9' {
        Some(((c as u32) - 48) as u8)
    } else if 'a' <= c && c <= 'f' {
        Some(((c as u32) - 87) as u8)
    } else if !lower && 'A' <= c && c <= 'F' {
        Some(((c as u32) - 55) as u8)
    } else {
        None
    }
}

/// The digits' values of `v[from..to]` without its `-` (`nibbles` of
/// `no_hyphens`).
#[verus_spec(r =>
    requires
        from <= to <= v@.len(),
    ensures
        r is Some == nibbles(no_hyphens(v@.subrange(from as int, to as int))) is Some,
        r is Some ==> r->Some_0@ == nibbles(no_hyphens(v@.subrange(from as int, to as int)))->Some_0,
)]
#[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
fn nibbles_of(v: &[char], from: usize, to: usize) -> Option<[u8; 32]> {
    proof_decl! { let ghost s = v@.subrange(from as int, to as int); }
    let mut out = [0u8; 32];
    let mut count: usize = 0;
    let mut i = from;
    proof! { assert(s.take(0) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= v@.len(),
            s == v@.subrange(from as int, to as int),
            count <= 32,
            no_hyphens(s.take(i - from)).len() == count,
            forall|m: int|
                0 <= m < count ==> hex_value(#[trigger] no_hyphens(s.take(i - from))[m]) is Some
                    && out@[m] == hex_value(no_hyphens(s.take(i - from))[m])->Some_0,
        decreases to - i,
    ))]
    while i < to {
        let c = v[i];
        proof_decl! { let ghost before = no_hyphens(s.take(i - from)); }
        proof! {
            assert(s.take(i + 1 - from).drop_last() =~= s.take(i - from));
            assert(s.take(i + 1 - from).last() == c);
            assert(s =~= s.take(i + 1 - from) + s.skip(i + 1 - from));
            lemma_no_hyphens_concat(s.take(i + 1 - from), s.skip(i + 1 - from));
        }
        if c != '-' {
            let Some(value) = nibble(c, false) else {
                proof! { assert(no_hyphens(s)[count as int] == c); }
                return None;
            };
            if count == 32 {
                proof! { assert(no_hyphens(s).len() > 32); }
                return None;
            }
            out[count] = value;
            count += 1;
        }
        i += 1;
    }
    proof! { assert(s.take(i - from) =~= s); }
    if count == 32 {
        proof! { assert(out@ =~= nibbles(no_hyphens(s))->Some_0); }
        Some(out)
    } else {
        None
    }
}

/// The values of the 32 hex digits `text` spells (`digits`).
#[verus_spec(r =>
    ensures
        r is Some == digits(text@) is Some,
        r is Some ==> r->Some_0@ == digits(text@)->Some_0 && all_nibbles(r->Some_0@),
)]
fn digits_of(text: &str) -> Option<[u8; 32]> {
    let chars = chars_of(text);
    let (start, end) = trim_range(chars.as_slice(), false);
    let urn = drop_all(chars.as_slice(), start, end, &['u', 'r', 'n', ':']);
    let uuid = drop_all(urn.as_slice(), 0, urn.len(), &['u', 'u', 'i', 'd', ':']);
    let (from, to) = trim_range(uuid.as_slice(), true);
    proof! {
        assert(urn@.subrange(0, urn@.len() as int) =~= urn@);
        assert(['u', 'r', 'n', ':']@ =~= seq!['u', 'r', 'n', ':']);
        assert(['u', 'u', 'i', 'd', ':']@ =~= seq!['u', 'u', 'i', 'd', ':']);
    }
    let digits = nibbles_of(uuid.as_slice(), from, to);
    proof! {
        if digits is Some {
            lemma_digits_nibbles(text@);
        }
    }
    digits
}

/// The bytes of 32 nibbles, two a byte (`bytes_of`): what [`Uuid::from_bytes`]
/// holds.
#[verus_spec(b => requires all_nibbles(n@), ensures b@ == bytes_of(n@))]
fn pack(n: &[u8; 32]) -> [u8; 16] {
    let mut b = [0u8; 16];
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 16,
            all_nibbles(n@),
            forall|k: int| 0 <= k < i ==> #[trigger] b@[k] == bytes_of(n@)[k],
        decreases 16 - i,
    ))]
    while i < 16 {
        b[i] = n[2 * i] * 16 + n[2 * i + 1];
        i += 1;
    }
    proof! { assert(b@ =~= bytes_of(n@)); }
    b
}

/// The canonical form of 32 nibbles, as a `String`.
#[verus_spec(out => requires all_nibbles(n@), ensures out@ == canonical_text(n@))]
fn canonical_string(n: &[u8; 32]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 32,
            all_nibbles(n@),
            out@ == canonical_text(n@).take(if i <= 8 { i as int } else { char_at(i - 1) + 1 }),
        decreases 32 - i,
    ))]
    while i < 32 {
        proof_decl! { let ghost before = out@; }
        if i == 8 || i == 12 || i == 16 || i == 20 {
            out.push('-');
        }
        out.push(hex_digit_exec(n[i]));
        proof! {
            let end = if i + 1 <= 8 { i + 1 } else { char_at(i as int) + 1 };
            assert(digit_at(char_at(i as int)) == i);
            assert(out@ =~= canonical_text(n@).take(end));
        }
        i += 1;
    }
    proof! { assert(canonical_text(n@).take(36) =~= canonical_text(n@)); }
    out
}

/// `text`'s canonical form ([`parse`]): lower case, hyphenated.
///
/// Proved: `canonical_of` — every spelling [`parse`] reads has exactly one
/// canonical form, which spells the same UUID (`lemma_canonical_idempotent`);
/// two spellings name the same UUID exactly when their canonical forms are
/// equal (`lemma_same_uuid`).
#[verus_spec(r =>
    ensures
        r is Some == canonical_of(text@) is Some,
        r is Some ==> r->Some_0@ == canonical_of(text@)->Some_0,
)]
pub fn canonical(text: &str) -> Option<String> {
    let digits = digits_of(text)?;
    proof! {
        lemma_digits_nibbles(text@);
    }
    Some(canonical_string(&digits))
}

/// The digits of `text` when it is written `8-4-4-4-12`, in either case or,
/// with `lower`, in lower case.
#[verus_spec(r =>
    ensures
        r is Some == shaped(text@, lower),
        r is Some ==> r->Some_0@ == shape_digits(text@) && all_nibbles(r->Some_0@),
)]
fn shape(text: &str, lower: bool) -> Option<[u8; 32]> {
    proof_decl! { let ghost t = text@; }
    let mut out = [0u8; 32];
    let mut chars = text.chars();
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            j <= 36,
            j <= t.len(),
            chars.remaining() == t.skip(j as int),
            forall|m: int|
                0 <= m < j ==> if hyphen_at(m) {
                    #[trigger] t[m] == '-'
                } else {
                    hex_value(t[m]) is Some && (lower ==> !('A' <= t[m] && t[m] <= 'F'))
                        && out@[digit_at(m)] == hex_value(t[m])->Some_0
                },
        ensures
            j == 36,
            t.len() == 36,
        decreases t.len() - j,
    ))]
    loop {
        let Some(c) = chars.next() else {
            if j < 36 {
                return None;
            }
            proof! { assert(t.skip(j as int).len() == 0); }
            break;
        };
        proof! { assert(c == t[j as int]); }
        if j == 36 {
            return None;
        }
        if j == 8 || j == 13 || j == 18 || j == 23 {
            if c != '-' {
                return None;
            }
        } else {
            let value = nibble(c, lower)?;
            let at = if j < 8 {
                j
            } else if j < 13 {
                j - 1
            } else if j < 18 {
                j - 2
            } else if j < 23 {
                j - 3
            } else {
                j - 4
            };
            out[at] = value;
        }
        j += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < 32 implies #[trigger] out@[i] == shape_digits(t)[i] by {
            assert(digit_at(char_at(i)) == i);
            assert(!hyphen_at(char_at(i)));
        }
    }
    proof! { assert(out@ =~= shape_digits(t)); }
    proof! {
        assert forall|i: int| 0 <= i < 32 implies #[trigger] out@[i] < 16 by {
            assert(!hyphen_at(char_at(i)));
            lemma_hex(t[char_at(i)], 0);
        }
    }
    Some(out)
}

/// Whether `text` is a UUID written `8-4-4-4-12`, hex digits in either case,
/// nothing around it.
#[verus_spec(r => ensures r == shaped(text@, false))]
pub fn is_hyphenated(text: &str) -> bool {
    shape(text, false).is_some()
}

/// Whether `text` is a UUID in its canonical form: [`is_hyphenated`], in
/// lower case.
///
/// Proved: exactly when [`canonical`] returns `text` itself.
#[verus_spec(r => ensures r == shaped(text@, true), r == (canonical_of(text@) == Some(text@)))]
pub fn is_canonical(text: &str) -> bool {
    proof! {
        lemma_canonical_iff(text@);
    }
    shape(text, true).is_some()
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Rust's `char::is_whitespace`: Unicode's `White_Space` property, what
/// `str::trim` drops.
pub open spec fn is_white_space(c: char) -> bool {
    let v = c as u32;
    (9 <= v <= 13) || v == 32 || v == 0x85 || v == 0xA0 || v == 0x1680 || (0x2000 <= v <= 0x200A)
        || v == 0x2028 || v == 0x2029 || v == 0x202F || v == 0x205F || v == 0x3000
}

/// What a trim drops: white space, or, with `braces`, `{` and `}`.
pub open spec fn trimmed(c: char, braces: bool) -> bool {
    if braces {
        c == '{' || c == '}'
    } else {
        is_white_space(c)
    }
}

/// `t` without the [`trimmed`] chars it starts with.
pub open spec fn trim_start(t: Seq<char>, braces: bool) -> Seq<char>
    decreases t.len(),
{
    if t.len() > 0 && trimmed(t[0], braces) {
        trim_start(t.drop_first(), braces)
    } else {
        t
    }
}

/// `t` without the [`trimmed`] chars it ends with.
pub open spec fn trim_end(t: Seq<char>, braces: bool) -> Seq<char>
    decreases t.len(),
{
    if t.len() > 0 && trimmed(t.last(), braces) {
        trim_end(t.drop_last(), braces)
    } else {
        t
    }
}

/// `str::trim` (white space) and `trim_matches(['{', '}'])` (`braces`).
pub open spec fn trim(t: Seq<char>, braces: bool) -> Seq<char> {
    trim_end(trim_start(t, braces), braces)
}

/// `str::replace(pat, "")`: each occurrence of `pat` dropped, from the left,
/// none overlapping the one before.
pub open spec fn without(t: Seq<char>, pat: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        t
    } else if 0 < pat.len() <= t.len() && t.take(pat.len() as int) == pat {
        without(t.skip(pat.len() as int), pat)
    } else {
        seq![t[0]] + without(t.skip(1), pat)
    }
}

/// `t` without its `-`.
pub open spec fn no_hyphens(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        t
    } else if t.last() == '-' {
        no_hyphens(t.drop_last())
    } else {
        no_hyphens(t.drop_last()).push(t.last())
    }
}

/// The hex digits [`parse`] reads from `t`: white space around it, `urn:`
/// and `uuid:` anywhere, braces around what is left and every `-` dropped.
pub open spec fn hex_digits(t: Seq<char>) -> Seq<char> {
    no_hyphens(
        trim(
            without(
                without(trim(t, false), seq!['u', 'r', 'n', ':']),
                seq!['u', 'u', 'i', 'd', ':'],
            ),
            true,
        ),
    )
}

/// The values of 32 hex digits, either case: `None` for anything else.
pub open spec fn nibbles(h: Seq<char>) -> Option<Seq<u8>> {
    if h.len() == 32 && forall|i: int| 0 <= i < 32 ==> #[trigger] hex_value(h[i]) is Some {
        Some(Seq::new(32, |i: int| hex_value(h[i])->Some_0))
    } else {
        None
    }
}

/// The UUID `t` spells by the rule in the module comment, as its 32 hex
/// digits' values: `None` when it spells none.
pub open spec fn digits(t: Seq<char>) -> Option<Seq<u8>> {
    nibbles(hex_digits(t))
}

/// Whether char `j` of the `8-4-4-4-12` form is a hyphen.
pub open spec fn hyphen_at(j: int) -> bool {
    j == 8 || j == 13 || j == 18 || j == 23
}

/// Which digit char `j` of the `8-4-4-4-12` form holds (not a hyphen).
pub open spec fn digit_at(j: int) -> int {
    if j < 8 {
        j
    } else if j < 13 {
        j - 1
    } else if j < 18 {
        j - 2
    } else if j < 23 {
        j - 3
    } else {
        j - 4
    }
}

/// How many digits the first `j` chars of the `8-4-4-4-12` form hold.
pub open spec fn digit_count(j: int) -> int {
    if j <= 8 {
        j
    } else if j <= 13 {
        j - 1
    } else if j <= 18 {
        j - 2
    } else if j <= 23 {
        j - 3
    } else {
        j - 4
    }
}

/// Where digit `i` of 32 sits in the `8-4-4-4-12` form.
pub open spec fn char_at(i: int) -> int {
    if i < 8 {
        i
    } else if i < 12 {
        i + 1
    } else if i < 16 {
        i + 2
    } else if i < 20 {
        i + 3
    } else {
        i + 4
    }
}

/// Whether every value is a nibble.
pub open spec fn all_nibbles(n: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < n.len() ==> #[trigger] n[i] < 16
}

/// The canonical form of the digits `n`: lower case, `8-4-4-4-12`.
pub open spec fn canonical_text(n: Seq<u8>) -> Seq<char> {
    Seq::new(
        36,
        |j: int|
            if hyphen_at(j) {
                '-'
            } else {
                hex_digit(n[digit_at(j)])
            },
    )
}

/// [`canonical`] as a spec: the canonical form of what `t` spells.
pub open spec fn canonical_of(t: Seq<char>) -> Option<Seq<char>> {
    match digits(t) {
        Some(n) => Some(canonical_text(n)),
        None => None,
    }
}

/// Whether `t` is written `8-4-4-4-12`, its digits in either case or, with
/// `lower`, in lower case.
pub open spec fn shaped(t: Seq<char>, lower: bool) -> bool {
    &&& t.len() == 36
    &&& forall|j: int|
        0 <= j < 36 ==> if hyphen_at(j) {
            #[trigger] t[j] == '-'
        } else {
            hex_value(t[j]) is Some && (lower ==> !('A' <= t[j] && t[j] <= 'F'))
        }
}

/// The 32 digits' values of a [`shaped`] text.
pub open spec fn shape_digits(t: Seq<char>) -> Seq<u8> {
    Seq::new(32, |i: int| hex_value(t[char_at(i)])->Some_0)
}

/// The 16 bytes of 32 digits, two a byte, the high nibble first.
pub open spec fn bytes_of(n: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| (n[2 * i] * 16 + n[2 * i + 1]) as u8)
}

/// A hex digit's value is a nibble, and the lower-case digit of a nibble
/// reads back as it.
proof fn lemma_hex(c: char, n: u8)
    ensures
        hex_value(c) is Some ==> hex_value(c)->Some_0 < 16,
        hex_value(c) is Some && !('A' <= c && c <= 'F') ==> hex_digit(hex_value(c)->Some_0) == c,
        n < 16 ==> hex_value(hex_digit(n)) == Some(n),
        n < 16 ==> !('A' <= hex_digit(n) && hex_digit(n) <= 'F'),
        n < 16 ==> hex_digit(n) != '-' && !is_white_space(hex_digit(n)) && hex_digit(n) != 'u'
            && hex_digit(n) != '{' && hex_digit(n) != '}',
{
    if hex_value(c) is Some && !('A' <= c && c <= 'F') {
        assert(((((c as u32) - 48) as u8 + 48) as u8) as char == c || ((((c as u32) - 87) as u8
            + 87) as u8) as char == c);
    }
}

/// Text without `pat`'s first char has no `pat` to drop.
proof fn lemma_without_none(t: Seq<char>, pat: Seq<char>)
    requires
        pat.len() > 0,
        forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] != pat[0],
    ensures
        without(t, pat) == t,
    decreases t.len(),
{
    if t.len() > 0 {
        if pat.len() <= t.len() {
            assert(t.take(pat.len() as int)[0] != pat[0]);
        }
        lemma_without_none(t.skip(1), pat);
        assert(seq![t[0]] + t.skip(1) =~= t);
    }
}

/// [`no_hyphens`] of a concatenation is the concatenation of each.
proof fn lemma_no_hyphens_concat(a: Seq<char>, b: Seq<char>)
    ensures
        no_hyphens(a + b) == no_hyphens(a) + no_hyphens(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(no_hyphens(a) + no_hyphens(b) =~= no_hyphens(a));
    } else {
        lemma_no_hyphens_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((no_hyphens(a) + no_hyphens(b.drop_last())).push(b.last()) =~= no_hyphens(a)
            + no_hyphens(b.drop_last()).push(b.last()));
    }
}

/// The digits of the first `j` chars of a [`shaped`] text are its first
/// digits, in order.
proof fn lemma_shaped_prefix(t: Seq<char>, lower: bool, j: int)
    requires
        shaped(t, lower),
        0 <= j <= 36,
    ensures
        no_hyphens(t.take(j)).len() == digit_count(j),
        forall|i: int|
            0 <= i < no_hyphens(t.take(j)).len() ==> #[trigger] no_hyphens(t.take(j))[i]
                == t[char_at(i)],
    decreases j,
{
    if j > 0 {
        lemma_shaped_prefix(t, lower, j - 1);
        assert(t.take(j).drop_last() =~= t.take(j - 1));
        assert(t.take(j).last() == t[j - 1]);
        if !hyphen_at(j - 1) {
            assert(t[j - 1] != '-');
            assert(char_at(digit_count(j - 1)) == j - 1);
        }
    } else {
        assert(t.take(0) =~= Seq::<char>::empty());
    }
}

/// A [`shaped`] text spells the UUID of its digits.
proof fn lemma_shaped_digits(t: Seq<char>, lower: bool)
    requires
        shaped(t, lower),
    ensures
        digits(t) == Some(shape_digits(t)),
{
    let urn = seq!['u', 'r', 'n', ':'];
    let uuid = seq!['u', 'u', 'i', 'd', ':'];
    assert forall|j: int| 0 <= j < 36 implies !trimmed(#[trigger] t[j], false) && !trimmed(
        t[j],
        true,
    ) && t[j] != 'u' by {
        if !hyphen_at(j) {
            lemma_hex(t[j], 0);
        }
    }
    assert(trim_start(t, false) == t);
    assert(trim_end(t, false) == t);
    lemma_without_none(t, urn);
    lemma_without_none(t, uuid);
    assert(trim_start(t, true) == t);
    assert(trim_end(t, true) == t);
    lemma_shaped_prefix(t, lower, 36);
    assert(t.take(36) =~= t);
    let h = no_hyphens(t);
    assert(h == hex_digits(t));
    assert(h.len() == 32);
    assert forall|i: int| 0 <= i < 32 implies #[trigger] hex_value(h[i]) is Some by {
        assert(h[i] == t[char_at(i)]);
        assert(!hyphen_at(char_at(i)));
    }
    assert(Seq::new(32, |i: int| hex_value(h[i])->Some_0) =~= shape_digits(t));
}

/// The canonical form of 32 nibbles is [`shaped`] in lower case, and its
/// digits are the nibbles.
proof fn lemma_canonical_text(n: Seq<u8>)
    requires
        n.len() == 32,
        all_nibbles(n),
    ensures
        shaped(canonical_text(n), true),
        shape_digits(canonical_text(n)) == n,
{
    let c = canonical_text(n);
    assert forall|j: int| 0 <= j < 36 && !hyphen_at(j) implies hex_value(#[trigger] c[j]) is Some
        && !('A' <= c[j] && c[j] <= 'F') by {
        lemma_hex(' ', n[digit_at(j)]);
    }
    assert forall|i: int| 0 <= i < 32 implies #[trigger] shape_digits(c)[i] == n[i] by {
        assert(digit_at(char_at(i)) == i);
        lemma_hex(' ', n[i]);
    }
    assert(shape_digits(c) =~= n);
}

/// The 32 digits' values of what a spelling spells are nibbles.
proof fn lemma_digits_nibbles(t: Seq<char>)
    requires
        digits(t) is Some,
    ensures
        digits(t)->Some_0.len() == 32,
        all_nibbles(digits(t)->Some_0),
{
    let h = hex_digits(t);
    assert forall|i: int| 0 <= i < 32 implies #[trigger] digits(t)->Some_0[i] < 16 by {
        lemma_hex(h[i], 0);
    }
}

/// Every spelling [`parse`] reads has one canonical form, which spells the
/// same UUID: [`canonical`] is idempotent.
pub proof fn lemma_canonical_idempotent(t: Seq<char>)
    requires
        canonical_of(t) is Some,
    ensures
        canonical_of(canonical_of(t)->Some_0) == canonical_of(t),
        digits(canonical_of(t)->Some_0) == digits(t),
{
    let n = digits(t)->Some_0;
    lemma_digits_nibbles(t);
    lemma_canonical_text(n);
    lemma_shaped_digits(canonical_text(n), true);
}

/// Two spellings name one UUID exactly when their canonical forms are equal.
pub proof fn lemma_same_uuid(x: Seq<char>, y: Seq<char>)
    requires
        digits(x) is Some,
        digits(y) is Some,
    ensures
        (digits(x) == digits(y)) == (canonical_of(x) == canonical_of(y)),
        (digits(x) == digits(y)) == (bytes_of(digits(x)->Some_0) == bytes_of(digits(y)->Some_0)),
{
    let (nx, ny) = (digits(x)->Some_0, digits(y)->Some_0);
    lemma_digits_nibbles(x);
    lemma_digits_nibbles(y);
    lemma_canonical_text(nx);
    lemma_canonical_text(ny);
    if canonical_of(x) == canonical_of(y) {
        assert(nx =~= ny);
    }
    if bytes_of(nx) == bytes_of(ny) {
        assert forall|i: int| 0 <= i < 32 implies nx[i] == ny[i] by {
            let k = i / 2;
            assert(bytes_of(nx)[k] == bytes_of(ny)[k]);
            assert(i == 2 * k || i == 2 * k + 1);
        }
        assert(nx =~= ny);
    }
}

/// A text is canonical exactly when it is its own canonical form. Public:
/// a caller reads off `shaped(t, true)` that a canonical form holds no
/// upper-case letter (opentide-compile's Defender rule id, #2941).
pub proof fn lemma_canonical_iff(t: Seq<char>)
    ensures
        shaped(t, true) == (canonical_of(t) == Some(t)),
{
    if shaped(t, true) {
        lemma_shaped_digits(t, true);
        let n = shape_digits(t);
        assert forall|j: int| 0 <= j < 36 implies #[trigger] canonical_text(n)[j] == t[j] by {
            if !hyphen_at(j) {
                assert(char_at(digit_at(j)) == j);
                lemma_hex(t[j], 0);
            }
        }
        assert(canonical_text(n) =~= t);
    }
    if canonical_of(t) == Some(t) {
        lemma_digits_nibbles(t);
        lemma_canonical_text(digits(t)->Some_0);
    }
}

} // verus!

/// `text` read as a UUID by the rule in the module comment (no signs,
/// underscores or inner blanks); `None` when it is not one.
///
/// Proved (`digits_of`, `pack`): `Some` exactly when `text` spells a UUID
/// (`digits`), holding the bytes of its 32 digits (`bytes_of`).
pub fn parse(text: &str) -> Option<Uuid> {
    digits_of(text).map(|digits| Uuid::from_bytes(pack(&digits)))
}

/// `text` as a UUID when it is written `8-4-4-4-12` (`shaped`).
fn hyphenated(text: &str) -> Option<Uuid> {
    shape(text, false).map(|digits| Uuid::from_bytes(pack(&digits)))
}

/// Whether `text` is a version 4 UUID written `8-4-4-4-12`, hex digits in
/// either case. The variant is not checked.
pub fn is_v4(text: &str) -> bool {
    hyphenated(text).is_some_and(|id| id.get_version_num() == 4)
}

/// Whether `text` is a UUID of one of the versions RFC 9562 defines (1 to 8) written
/// `8-4-4-4-12`, hex digits in either case: a rule's `metadata.uuid`, which may be the id a
/// rule was imported with (a Sigma rule's `id`, often a version 1 UUID). The nil UUID
/// (version 0) and the max UUID (version 15) name no object. The variant is not checked, as
/// [`is_v4`] does not check it.
pub fn is_versioned(text: &str) -> bool {
    hyphenated(text).is_some_and(|id| (1..=8).contains(&id.get_version_num()))
}

/// An identifier as objects and signals are compared by it: with its ASCII letters in lower
/// case, and every other character as written (RFC 0011: UUIDs compare without regard to
/// case). One fold for `validate` and the editor, so that they agree on what names what: a
/// Unicode `to_lowercase` would also join `x-É` with `x-é`, and change a text's length in
/// bytes. Borrowed when the text is lower case already, which a canonical UUID always is. No
/// trimming: a padded identifier is not the identifier.
pub fn fold_case(text: &str) -> std::borrow::Cow<'_, str> {
    if text.bytes().any(|byte| byte.is_ascii_uppercase()) {
        std::borrow::Cow::Owned(text.to_ascii_lowercase())
    } else {
        std::borrow::Cow::Borrowed(text)
    }
}

/// Whether two identifiers are the same one, without regard to the case of ASCII letters
/// ([`fold_case`]).
pub fn same_case(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifiers_fold_by_ascii_letters_alone() {
        assert_eq!(fold_case("ABC-0a"), "abc-0a");
        assert!(matches!(fold_case("abc-0a"), std::borrow::Cow::Borrowed(_)));
        // A letter beyond ASCII is left as written: `x-É` is not `x-é`, and the bytes keep
        // their offsets.
        assert_eq!(fold_case("x-É"), "x-É");
        assert_ne!(fold_case("x-É"), fold_case("x-é"));
        assert_eq!(fold_case("X-É"), "x-É");
        assert!(same_case("ABC", "abc"));
        assert!(!same_case("x-É", "x-é"));
        assert!(!same_case("abc", "abc "));
    }

    const V4: &str = "0000000a-0000-4000-8003-00000000000b";

    /// Each input, what [`canonical`] makes of it, and which of
    /// [`is_hyphenated`] (`h`), [`is_canonical`] (`c`), [`is_v4`] (`4`) and
    /// [`is_versioned`] (`v`) hold.
    const CASES: [(&str, Option<&str>, &str); 27] = [
        (V4, Some(V4), "hc4v"),
        ("0000000A-0000-4000-8003-00000000000B", Some(V4), "h4v"),
        (" 0000000a-0000-4000-8003-00000000000b\n", Some(V4), ""),
        ("0000000a000040008003000000000000b", None, ""),
        ("0000000a00004000800300000000000b", Some(V4), ""),
        ("{0000000a-0000-4000-8003-00000000000b}", Some(V4), ""),
        ("{0000000a00004000800300000000000b}", Some(V4), ""),
        (
            "urn:uuid:0000000a-0000-4000-8003-00000000000b",
            Some(V4),
            "",
        ),
        ("uuid:0000000a-0000-4000-8003-00000000000b", Some(V4), ""),
        ("0000-000a-0000-4000-8003-00000000000b", Some(V4), ""),
        // Other versions are UUIDs; only `is_v4` refuses them, and `is_versioned`
        // takes each version from 1 to 8 and no other.
        (V1, Some(V1), "hcv"),
        ("6BA7B810-9DAD-11D1-80B4-00C04FD430C8", Some(V1), "hv"),
        (V3, Some(V3), "hcv"),
        (V8, Some(V8), "hcv"),
        (V9, Some(V9), "hc"),
        (NIL, Some(NIL), "hc"),
        (MAX, Some(MAX), "hc"),
        // The variant is not checked.
        (V4_NCS, Some(V4_NCS), "hc4v"),
        ("0000000a-0000-4000-8003-00000000000", None, ""),
        ("0000000g-0000-4000-8003-00000000000b", None, ""),
        ("0000000a-0000-4000-8003+00000000000b", None, ""),
        ("+000000a-0000-4000-8003-00000000000b", None, ""),
        ("0000000a-0000-4000-8003-00000000000é", None, ""),
        ("😀000000a-0000-4000-8003-00000000000b", None, ""),
        ("not-a-uuid", None, ""),
        ("", None, ""),
        ("{}", None, ""),
    ];
    const V1: &str = "6ba7b810-9dad-11d1-80b4-00c04fd430c8";
    const NIL: &str = "00000000-0000-0000-0000-000000000000";
    const MAX: &str = "ffffffff-ffff-ffff-ffff-ffffffffffff";
    const V3: &str = "6fa459ea-ee8a-3ca4-894e-db77e160355e";
    const V8: &str = "320c3d4d-cc00-875b-8ec9-32d5f69181c0";
    const V9: &str = "320c3d4d-cc00-975b-8ec9-32d5f69181c0";
    const V4_NCS: &str = "00000000-0000-4000-0000-000000000000";

    #[test]
    fn one_rule_for_every_form() {
        for (text, expected, holds) in CASES {
            assert_eq!(canonical(text).as_deref(), expected, "canonical({text:?})");
            assert_eq!(parse(text).is_some(), expected.is_some(), "parse({text:?})");
            assert_eq!(
                is_hyphenated(text),
                holds.contains('h'),
                "is_hyphenated({text:?})"
            );
            assert_eq!(
                is_canonical(text),
                holds.contains('c'),
                "is_canonical({text:?})"
            );
            assert_eq!(is_v4(text), holds.contains('4'), "is_v4({text:?})");
            assert_eq!(
                is_versioned(text),
                holds.contains('v'),
                "is_versioned({text:?})"
            );
        }
    }

    /// The proofs read white space from [`is_white_space`]'s table: it is
    /// `char::is_whitespace`, what `str::trim` drops, for every char.
    #[test]
    fn the_white_space_table_is_rusts() {
        for c in (0..=u32::from(char::MAX)).filter_map(char::from_u32) {
            assert_eq!(white_space(c), c.is_whitespace(), "{c:?}");
        }
    }

    #[test]
    fn the_finder_finds_the_hyphenated_form_in_either_case() {
        let text = format!("detection_model: {} # é {V4}", V4.to_uppercase());
        let found: Vec<&str> = finder().find_iter(&text).map(|m| m.as_str()).collect();
        assert_eq!(found, [V4.to_uppercase().as_str(), V4]);
    }
}
