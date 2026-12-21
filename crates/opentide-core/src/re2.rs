//! Verus: proved in #4121
//!
//! RE2's pattern syntax, read once (#4121, epic #4114).
//!
//! Three crates read RE2 syntax, each for its own host: Exabeam's `RGX` patterns and YARA-L's
//! regular expressions are rewritten for `regex-syntax` (which is not RE2) and parsed by it;
//! Sigma's `re` modifier is read by RE2's own rules and handed to `regex` normalised. They used
//! to read it three times, with three sets of limits and escapes. This module is the one reader.
//! What differs between the crates is a [`Dialect`], a plain value: each difference is a field,
//! and a crate's observable behaviour is the behaviour of its dialect.
//!
//! # Where the crates differ
//!
//! | | Exabeam | YARA-L |
//! |---|---|---|
//! | refusals before `regex-syntax` reads it (trailing backslash, back-references, a class name RE2 lacks, `a**`, `a*+`, a count over 1000 or a product of nested counts over 1000 (`(a{500}){3}`), look-arounds, atomic groups, group names, depth over 1000, flags outside `imsU`) | yes ([`Refusal`]) | only `a**`, `a*+`, `a{2}{3}` ([`Refusal::BadRepetition`], [`Refusal::PossessiveQuantifier`]), and a count over 1000 or a product of nested counts over 1000 (`counts`), not inside RE2's class (`[]a**]`; found by RE2's class grammar, for the refusals only); the rest (`\1`, …) is left to `regex-syntax` |
//! | hex digits of `\x{..}` | upper case | lower case |
//! | `\Q..\E` | each character as `\x{..}` | each character, after a backslash when `regex-syntax` escapes it |
//! | `\p{..}`, `\P{..}`, `\x{..}` | the braces belong to the escape | the braces belong to the escape; without its `}`, `\p` and then a `{` that starts no repetition, which `regex-syntax` refuses |
//! | `\C` (any byte) | left for `regex-syntax`, which refuses it | `.` |
//! | `\/` | `\x{2F}` | `/` |
//! | `\` and an ASCII punctuation character | `\x{..}` of it | kept as written (`\.`) |
//! | a character class | read as RE2 reads it (the first `]` is a literal, `[` `&` `~` are literals, `[:name:]`) | the output: any `[` starts one, any `]` ends it, and only a `{` outside one is looked at; the refusals: RE2's class (`class_close`) |
//! | `]` and `}` outside a class | `\x{5D}`, `\x{7D}` | as written |
//!
//! Both turn a `{` that starts no repetition into a literal, and an octal escape into the code
//! point it names.
//!
//! # What is proved
//!
//! For every pattern and every dialect (`cargo xtask verify`): no pattern panics or overflows
//! the reader (every index stays in the pattern, every count fits, each step moves the cursor
//! on, a character at a time, so always onto a char boundary); and when the reader takes a
//! pattern its output is the pattern rewritten piece by piece (`rewrites`): every character
//! of the pattern is kept, as itself, after a backslash, or as its code point, but for the
//! syntax that names no character of its own (`\Q`, `\E`, an octal escape, a named group's
//! opening). What the reader refuses is the reader's own choice, and a test holds each crate's
//! dialect to the reader it replaced.

use vstd::prelude::*;

mod strict;
use strict::product;
pub use strict::{Fault, Scripts, read};
#[cfg(verus_keep_ghost)]
use strict::{flag_text, renders_strict};

/// What a pattern's reader does, field by field (the table above). `Dialect::EXABEAM` and
/// `Dialect::YARAL` are the two the engine's crates use.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "a dialect is a set of independent switches"
)]
pub struct Dialect {
    /// Refuse what RE2 refuses before `regex-syntax` reads the pattern (see [`Refusal`]).
    pub refuse: bool,
    /// Write the hex digits of `\x{..}` in upper case, not lower case.
    pub upper_hex: bool,
    /// Write a `\Q..\E` run's characters after a backslash when `regex-syntax` escapes them,
    /// not as `\x{..}`.
    pub quote_meta: bool,
    /// The braces of `\p{..}`, `\P{..}` and `\x{..}` belong to the escape.
    pub braced: bool,
    /// `\C` is any byte: written `.`.
    pub any_byte: bool,
    /// `\/` is a slash: written `/`.
    pub slash: bool,
    /// `\` and an ASCII punctuation character is written as `\x{..}` of it.
    pub punct_hex: bool,
    /// A character class is read as RE2 reads it, item by item.
    pub class_machine: bool,
    /// `]` and `}` outside a class are written as `\x{..}`.
    pub close_hex: bool,
    /// Refuse a repetition of a repetition (`a**`, `a*+`, `a{2}{3}`), as RE2 does; a lazy `?`
    /// after a repetition belongs to it.
    pub stacked: bool,
    /// Refuse a count over [`MAX_REPEAT`] and counts nested so that their product is over it
    /// (`a{1001}`, `(a{500}){3}`), as RE2 does; a group is any `(` outside a class.
    pub counts: bool,
}

#[verus_verify]
impl Dialect {
    /// Exabeam's `RGX` patterns.
    pub const EXABEAM: Dialect = Dialect {
        refuse: true,
        upper_hex: true,
        quote_meta: false,
        braced: true,
        any_byte: false,
        slash: false,
        punct_hex: true,
        class_machine: true,
        close_hex: true,
        stacked: true,
        counts: true,
    };

    /// YARA-L's regular expressions: the braces of `\p{..}` and `\x{..}` belong to the escape, a
    /// repetition of a repetition is refused, and so are a count over 1000 and a product of nested
    /// counts over 1000, as in Exabeam; every other refusal is left to `regex-syntax`.
    pub const YARAL: Dialect = Dialect {
        refuse: false,
        upper_hex: false,
        quote_meta: true,
        braced: true,
        any_byte: true,
        slash: true,
        punct_hex: false,
        class_machine: false,
        close_hex: false,
        stacked: true,
        counts: true,
    };
}

/// RE2's largest repetition count.
#[verus_verify]
pub const MAX_REPEAT: u32 = 1000;

/// RE2's deepest nesting of groups (Exabeam's refusal).
#[verus_verify]
pub const MAX_DEPTH: u32 = 1000;

/// RE2's ASCII classes, `[[:alpha:]]`.
pub const POSIX_CLASSES: [&str; 14] = [
    "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print", "punct",
    "space", "upper", "word", "xdigit",
];

/// Why RE2 refuses a pattern, as [`rewrite`] finds it, with the spans of the names a message
/// quotes (character offsets into the pattern).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// A backslash ends the pattern.
    TrailingBackslash,
    /// `\Q` inside a character class.
    QuoteInClass,
    /// `\1` and the like: RE2 has no back-references.
    BackReference,
    /// `\p{`, `\x{` without its `}`.
    MissingBrace,
    /// `[[:name:]]` with a name RE2 does not have: the name's span.
    PosixClass(usize, usize),
    /// `a*+`.
    PossessiveQuantifier,
    /// A repetition of a repetition: the operator that repeats it.
    BadRepetition(char),
    /// A count above [`MAX_REPEAT`], or counts nested so that their product is above it:
    /// `a{1001}`, `(a{500}){3}` (RE2's "bad repetition operator").
    RepetitionTooLarge,
    /// `(?=`, `(?!`, `(?<=`, `(?<!`.
    LookAround,
    /// `(?>`.
    AtomicGroup,
    /// A capture group name RE2 does not take: the name's span.
    GroupName(usize, usize),
    /// A capture group name used twice: the name's span.
    DuplicateGroupName(usize, usize),
    /// Groups nested deeper than [`MAX_DEPTH`].
    TooDeep,
    /// A flag other than `i`, `m`, `s`, `U`.
    Flag(char),
}

/// Whether `chars[from..to]` names one of RE2's ASCII classes (`POSIX_CLASSES`).
#[must_use]
pub fn posix_class(chars: &[char], from: usize, to: usize) -> bool {
    chars.get(from..to).is_some_and(|name| {
        POSIX_CLASSES
            .iter()
            .any(|class| class.chars().eq(name.iter().copied()))
    })
}

/// Whether `name`, the text between the braces of `\p{..}` or after `\p`, is a property RE2
/// takes: `Any`, one of its general categories (`L`, `Lu`, …) or a script the host knows by a
/// name of RE2's shape (`Greek`, `Old_Italic`), with an optional leading `^`. Not `Letter`,
/// `Alphabetic`, `sc=Greek` or `greek`, which `regex-syntax` takes and RE2 refuses.
#[must_use]
pub fn property<S: Scripts>(name: &[char], scripts: &mut S) -> bool {
    let from = usize::from(name.first() == Some(&'^'));
    strict::known_property(name, from, name.len(), scripts)
}

/// Whether `chars[from..to]` names one of RE2's ASCII classes: a lookup in a table,
/// uninterpreted in the proof of `rewrite` (its answer only picks a refusal), but for the
/// shape of the names it takes: one or more lower-case ASCII letters, as `POSIX_CLASSES` has them.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r ==> from < to <= chars@.len() && forall|k: int|
            from <= k < to ==> 'a' <= #[trigger] chars@[k] <= 'z',
)]
fn is_posix_class(chars: &[char], from: usize, to: usize) -> bool {
    posix_class(chars, from, to)
}

/// Whether `regex-syntax` escapes `c` as a literal (`regex_syntax::is_meta_character`).
#[verus_spec(r =>
    ensures
        r == meta(c),
)]
fn is_meta(c: char) -> bool {
    matches!(
        c,
        '\\' | '.'
            | '+'
            | '*'
            | '?'
            | '('
            | ')'
            | '|'
            | '['
            | ']'
            | '{'
            | '}'
            | '^'
            | '$'
            | '#'
            | '&'
            | '-'
            | '~'
    )
}

/// An octal digit.
#[verus_spec(r =>
    ensures
        r == is_octal(c),
)]
fn is_octal_char(c: char) -> bool {
    matches!(c, '0'..='7')
}

/// The hex digit of `d`, below 16.
#[verus_spec(c =>
    requires
        d < 16,
    ensures
        c == hex_digit(upper, d as nat),
)]
#[expect(clippy::cast_possible_truncation, reason = "`d < 16`")]
fn hex_digit_of(upper: bool, d: u32) -> char {
    let b: u8 = if d < 10 {
        48 + d as u8
    } else if upper {
        55 + d as u8
    } else {
        87 + d as u8
    };
    b as char
}

/// Appends the hex digits of `v`.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + hex_digits(upper, v as nat),
    decreases v,
)]
fn push_hex_digits(out: &mut String, upper: bool, v: u32) {
    if v >= 16 {
        push_hex_digits(out, upper, v / 16);
    }
    out.push(hex_digit_of(upper, v % 16));
    proof! {
        assert(out@ =~= old(out)@ + hex_digits(upper, v as nat));
    }
}

/// Appends `\x{H}`, `v` in hex.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + hex(upper, v as nat),
)]
fn push_hex(out: &mut String, upper: bool, v: u32) {
    out.push('\\');
    out.push('x');
    out.push('{');
    push_hex_digits(out, upper, v);
    out.push('}');
    proof! { assert(out@ =~= old(out)@ + hex(upper, v as nat)); }
}

/// Appends `chars[from..to]`.
#[verus_spec(
    requires
        from <= to <= chars@.len(),
    ensures
        final(out)@ == old(out)@ + chars@.subrange(from as int, to as int),
)]
fn push_chars(out: &mut String, chars: &[char], from: usize, to: usize) {
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= k <= to <= chars@.len(),
            out@ == old(out)@ + chars@.subrange(from as int, k as int),
        decreases to - k,
    ))]
    while k < to {
        out.push(chars[k]);
        k += 1;
        proof! { assert(out@ =~= old(out)@ + chars@.subrange(from as int, k as int)); }
    }
}

/// The first `c` at or after `from`.
#[verus_spec(r =>
    ensures
        r matches Some(at) ==> from <= at < chars@.len() && chars@[at as int] == c
            && (forall|k: int| from <= k < at ==> chars@[k] != c)
            && find_from(chars@, from as int, c) == at,
        r is None ==> (forall|k: int| from <= k < chars@.len() ==> chars@[k] != c)
            && find_from(chars@, from as int, c) == chars@.len(),
)]
fn find_char(chars: &[char], from: usize, c: char) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at,
            forall|k: int| from <= k < at ==> chars@[k] != c,
            find_from(chars@, from as int, c) == find_from(chars@, at as int, c),
        decreases chars@.len() - at,
    ))]
    while at < chars.len() {
        if chars[at] == c {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The first `:]` at or after `from`: where a POSIX class's name ends.
#[verus_spec(r =>
    ensures
        r matches Some(at) ==> from <= at && at + 2 <= chars@.len() && chars@[at as int] == ':'
            && chars@[at as int + 1] == ']',
        r is None ==> no_posix_end_from(chars@, from as int),
        r matches Some(at) ==> posix_from(chars@, from as int) == at,
        r is None ==> posix_from(chars@, from as int) == chars@.len(),
)]
fn find_posix_end(chars: &[char], from: usize) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at,
            forall|k: int|
                from <= k < at && k + 1 < chars@.len() ==> !(#[trigger] chars@[k] == ':'
                    && chars@[k + 1] == ']'),
            posix_from(chars@, from as int) == posix_from(chars@, at as int),
        decreases chars@.len() - at,
    ))]
    while at < chars.len() && chars.len() - at >= 2 {
        if chars[at] == ':' && chars[at + 1] == ']' {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Where RE2's character class ends, for the `[` at `i`: the index after the `]` that closes it,
/// or the length when none does. RE2's class: an optional `^`, then a `]` right there is a
/// literal, then items up to an unescaped `]`: a backslash and the character after it (and for
/// `\p{`, `\P{`, `\x{`, up to and including the `}`, when there is one), `[:name:]` as a unit,
/// and any other character alone (a lone `[` is a literal). `none_from` is a memo: no `:]` at or
/// after it, so that a `[:` with none after it is looked up once for the whole pattern.
///
/// For a dialect that reads no classes (YARA-L): its output tracks classes crudely, and this is
/// what its refusals use, never its output.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '[',
        no_posix_end_from(chars@, *old(none_from) as int),
    ensures
        i < r <= chars@.len(),
        no_posix_end_from(chars@, *final(none_from) as int),
)]
fn class_close(chars: &[char], i: usize, none_from: &mut usize) -> usize {
    let len = chars.len();
    let mut j = i + 1;
    if j < len && chars[j] == '^' {
        j += 1;
    }
    if j < len && chars[j] == ']' {
        j += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < j <= len == chars@.len(),
            no_posix_end_from(chars@, *none_from as int),
        decreases len - j,
    ))]
    while j < len {
        let c = chars[j];
        if c == ']' {
            return j + 1;
        }
        if c == '\\' {
            if j + 1 >= len {
                return len;
            }
            let next = chars[j + 1];
            if (next == 'p' || next == 'P' || next == 'x') && j + 2 < len && chars[j + 2] == '{' {
                if let Some(close) = find_char(chars, j + 3, '}') {
                    j = close + 1;
                } else {
                    j += 2;
                }
            } else {
                j += 2;
            }
        } else if c == '[' && j + 1 < len && chars[j + 1] == ':' {
            let found = if j + 2 >= *none_from {
                None
            } else {
                let found = find_posix_end(chars, j + 2);
                if found.is_none() {
                    *none_from = j + 2;
                }
                found
            };
            if let Some(end) = found {
                j = end + 2;
            } else {
                j += 1;
            }
        } else {
            j += 1;
        }
    }
    len
}

/// Whether every character of `chars[from..to]` is an ASCII lower-case letter.
#[verus_spec(
    requires
        to <= chars@.len(),
)]
fn all_lower(chars: &[char], from: usize, to: usize) -> bool {
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= chars@.len(),
        decreases to - k,
    ))]
    while k < to {
        if !chars[k].is_ascii_lowercase() {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether `chars[from..to]` is a name RE2 takes for a group: ASCII letters, digits and `_`,
/// at least one.
#[verus_spec(
    requires
        to <= chars@.len(),
)]
fn is_group_name(chars: &[char], from: usize, to: usize) -> bool {
    if from >= to {
        return false;
    }
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= chars@.len(),
        decreases to - k,
    ))]
    while k < to {
        if !(chars[k].is_ascii_alphanumeric() || chars[k] == '_') {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether a group already took the name `chars[from..to]`.
#[verus_spec(
    requires
        from <= to <= chars@.len(),
        names_within(names@, chars@.len() as int),
)]
fn named_before(chars: &[char], names: &[(usize, usize)], from: usize, to: usize) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= chars@.len(),
            names_within(names@, chars@.len() as int),
        decreases names@.len() - n,
    ))]
    while n < names.len() {
        let (a, b) = names[n];
        if b - a == to - from {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= k <= to - from,
                    b - a == to - from,
                    a <= b <= chars@.len(),
                    from <= to <= chars@.len(),
                decreases to - from - k,
            ))]
            while k < to - from && chars[a + k] == chars[from + k] {
                k += 1;
            }
            if k == to - from {
                return true;
            }
        }
        n += 1;
    }
    false
}

/// The first flag of `chars[from..to]` RE2 does not have (`i`, `m`, `s`, `U`, and `-` before the
/// ones turned off).
#[verus_spec(
    requires
        to <= chars@.len(),
)]
fn bad_flag(chars: &[char], from: usize, to: usize) -> Option<char> {
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= chars@.len(),
        decreases to - k,
    ))]
    while k < to {
        let f = chars[k];
        if !(f == 'i' || f == 'm' || f == 's' || f == 'U' || f == '-') {
            return Some(f);
        }
        k += 1;
    }
    None
}

/// The digits at `from`: where they end, and their value, `u32::MAX` past it; `None` for no
/// digit.
#[verus_spec(r =>
    requires
        from <= chars@.len(),
    ensures
        from <= r.0 <= chars@.len(),
        r.1 is None <==> r.0 == from,
)]
fn digits(chars: &[char], from: usize) -> (usize, Option<u32>) {
    let mut at = from;
    let mut value: u32 = 0;
    let mut over = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= chars@.len(),
        decreases chars@.len() - at,
    ))]
    while at < chars.len() && chars[at].is_ascii_digit() {
        let d = chars[at] as u32 - '0' as u32;
        if !over {
            if value > 429_496_729 || (value == 429_496_729 && d > 5) {
                over = true;
            } else {
                value = value * 10 + d;
            }
        }
        at += 1;
    }
    if at == from {
        (at, None)
    } else if over {
        (at, Some(u32::MAX))
    } else {
        (at, Some(value))
    }
}

/// `{n}`, `{n,}` or `{n,m}` at `at`: the index after `}` and the counts.
#[verus_spec(r =>
    requires
        at < chars@.len(),
    ensures
        r matches Some(found) ==> at < found.0 <= chars@.len(),
)]
fn repetition_at(chars: &[char], at: usize) -> Option<(usize, u32, Option<u32>)> {
    let len = chars.len();
    let (i, low) = digits(chars, at + 1);
    let low = low?;
    if i >= len {
        return None;
    }
    let (i, high) = if chars[i] == '}' {
        (i, Some(low))
    } else if chars[i] == ',' {
        if i + 1 < len && chars[i + 1] == '}' {
            (i + 1, None)
        } else {
            let (j, high) = digits(chars, i + 1);
            (j, Some(high?))
        }
    } else {
        return None;
    };
    if i >= len || chars[i] != '}' {
        return None;
    }
    Some((i + 1, low, high))
}

/// The octal digits that follow the backslash at `at`, at most three.
#[verus_spec(r =>
    requires
        at + 1 <= chars@.len(),
    ensures
        r <= 3,
        at + 1 + r <= chars@.len(),
        forall|k: int| at + 1 <= k < at + 1 + r ==> is_octal(#[trigger] chars@[k]),
        r < 3 && at + 1 + r < chars@.len() ==> !is_octal(chars@[at as int + 1 + r as int]),
)]
fn octal_digits(chars: &[char], at: usize) -> usize {
    let n = chars.len();
    let mut r = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= 3,
            at + 1 + r <= n,
            n == chars@.len(),
            forall|k: int| at + 1 <= k < at + 1 + r ==> is_octal(#[trigger] chars@[k]),
        decreases 3 - r,
    ))]
    while r < 3 && at + 1 + r < n && is_octal_char(chars[at + 1 + r]) {
        r += 1;
    }
    r
}

/// The value of the `count` octal digits that follow the backslash at `at`.
#[verus_spec(v =>
    requires
        count <= 3,
        at + 1 + count <= chars@.len(),
        forall|k: int| at + 1 <= k < at + 1 + count ==> is_octal(#[trigger] chars@[k]),
    ensures
        v as nat == octal(chars@.subrange(at as int + 1, at as int + 1 + count as int)),
        v < 512,
)]
fn octal_value(chars: &[char], at: usize, count: usize) -> u32 {
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: the proof reads `len`, a build erases it"
        )
    )]
    let len = chars.len();
    let mut v: u32 = 0;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == chars@.len(),
            k <= count <= 3,
            at + 1 + count <= chars@.len(),
            forall|j: int| at + 1 <= j < at + 1 + count ==> is_octal(#[trigger] chars@[j]),
            v as nat == octal(chars@.subrange(at as int + 1, at as int + 1 + k as int)),
            k == 0 ==> v == 0,
            k == 1 ==> v < 8,
            k == 2 ==> v < 64,
            k == 3 ==> v < 512,
        decreases count - k,
    ))]
    while k < count {
        proof! {
            assert(is_octal(chars@[(at + 1 + k) as int]));
        }
        let digit = chars[at + 1 + k] as u32 - 48;
        v = v * 8 + digit;
        k += 1;
        proof! {
            let sub = chars@.subrange(at as int + 1, at as int + 1 + k as int);
            assert(sub.drop_last() =~= chars@.subrange(at as int + 1, at as int + k as int));
        }
    }
    v
}

/// The escape that starts with the `\` at `i`, rewritten: the index after it, or why RE2
/// refuses it.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '\\',
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i < j && done(Some(d), chars@, j as int, final(out)@),
)]
#[expect(
    clippy::too_many_lines,
    reason = "one branch per kind of escape, as RE2 reads them"
)]
fn escape(
    chars: &[char],
    i: usize,
    in_class: bool,
    d: Dialect,
    out: &mut String,
) -> Result<usize, Refusal> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    if i + 1 >= len {
        if d.refuse {
            return Err(Refusal::TrailingBackslash);
        }
        out.push('\\');
        proof! {
            assert(out@ =~= before + chars@.subrange(i as int, i + 1));
            lemma_piece(Some(d), chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
        }
        return Ok(i + 1);
    }
    let next = chars[i + 1];
    if next == 'Q' && in_class && d.refuse {
        return Err(Refusal::QuoteInClass);
    }
    if next.is_ascii_digit() {
        // RE2: `\0`, and `\1`-`\7` before another octal digit, are octal (up to three
        // digits); any other digit is a back-reference.
        if next == '0' || (next <= '7' && i + 2 < len && is_octal_char(chars[i + 2])) {
            let count = octal_digits(chars, i);
            let code = octal_value(chars, i, count);
            push_hex(out, d.upper_hex, code);
            proof! {
                let piece = chars@.subrange(i as int, i as int + 1 + count as int);
                assert(piece.drop_first() =~= chars@.subrange(
                    i as int + 1,
                    i as int + 1 + count as int,
                ));
                assert(piece[0] == '\\');
                assert(piece[1] == chars@[i as int + 1]);
                assert(count > 1 || next == '0');
                assert forall|k: int| 1 <= k < piece.len() implies is_octal(
                    #[trigger] piece[k],
                ) by {
                    assert(piece[k] == chars@[i as int + k]);
                }
                assert(is_octal_escape(piece));
                lemma_piece(
                    Some(d),
                    chars@,
                    i as int,
                    i as int + 1 + count as int,
                    before,
                    hex(d.upper_hex, code as nat),
                );
            }
            return Ok(i + 1 + count);
        }
        if d.refuse {
            return Err(Refusal::BackReference);
        }
    }
    if next == 'Q' {
        // `\Q…\E` (or to the end): every character is literal.
        let mut j = i + 2;
        proof! {
            assert(chars@.subrange(i as int + 2, i as int + 2) =~= Seq::<char>::empty());
            assert(out@ =~= before + quoted(d, Seq::empty()));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == chars@.len(),
                i + 2 <= j <= len,
                out@ == before + quoted(d, chars@.subrange(i as int + 2, j as int)),
            decreases len - j,
        ))]
        while j < len && !(chars[j] == '\\' && j + 1 < len && chars[j + 1] == 'E') {
            proof_decl! { let ghost was = out@; }
            let c = chars[j];
            if d.quote_meta {
                if is_meta(c) {
                    out.push('\\');
                }
                out.push(c);
            } else {
                push_hex(out, d.upper_hex, c as u32);
            }
            proof! {
                let q = chars@.subrange(i as int + 2, j as int);
                let q1 = chars@.subrange(i as int + 2, j as int + 1);
                assert(q1.drop_last() =~= q);
                assert(q1.last() == c);
                if d.quote_meta {
                    if meta(c) {
                        assert(out@ =~= was + seq!['\\', c]);
                    } else {
                        assert(out@ =~= was + seq![c]);
                    }
                }
                assert(out@ =~= before + quoted(d, q1));
            }
            j += 1;
        }
        proof! {
            let q = chars@.subrange(i as int + 2, j as int);
            let head = seq!['\\', 'Q'];
            if j < len {
                let piece = chars@.subrange(i as int, j as int + 2);
                assert(piece =~= head + q + seq!['\\', 'E']);
                assert(renders_dialect(d, piece, quoted(d, q)));
                lemma_piece(Some(d), chars@, i as int, j as int + 2, before, quoted(d, q));
            } else {
                let piece = chars@.subrange(i as int, j as int);
                assert(piece =~= head + q);
                assert(renders_dialect(d, piece, quoted(d, q)));
                lemma_piece(Some(d), chars@, i as int, j as int, before, quoted(d, q));
            }
        }
        if j < len {
            return Ok(j + 2);
        }
        return Ok(len);
    }
    if d.braced && (next == 'p' || next == 'P' || next == 'x') && i + 2 < len && chars[i + 2] == '{'
    {
        // `\p{Greek}`, `\x{263a}`: the braces belong to the escape.
        // Without its `}`: refused by a dialect that refuses; otherwise written as `\p`, `{` and
        // the rest, which `regex-syntax` refuses.
        if let Some(close) = find_char(chars, i + 3, '}') {
            push_chars(out, chars, i, close + 1);
            proof! {
                lemma_piece(Some(d), chars@, i as int, close + 1, before, chars@.subrange(i as int, close + 1));
            }
            return Ok(close + 1);
        }
        if d.refuse {
            return Err(Refusal::MissingBrace);
        }
    }
    if d.any_byte && next == 'C' {
        // RE2: `\C` is any byte; `regex-syntax` has no escape for it.
        out.push('.');
        proof! {
            assert(chars@.subrange(i as int, i + 2) =~= seq!['\\', 'C']);
            assert(out@ =~= before + seq!['.']);
            lemma_piece(Some(d), chars@, i as int, i + 2, before, seq!['.']);
        }
        return Ok(i + 2);
    }
    if d.slash && next == '/' {
        // `\/` is a literal slash in a YARA-L regex literal.
        out.push('/');
        proof! {
            assert(chars@.subrange(i as int, i + 2) =~= seq!['\\', '/']);
            assert(out@ =~= before + seq!['/']);
            lemma_piece(Some(d), chars@, i as int, i + 2, before, seq!['/']);
        }
        return Ok(i + 2);
    }
    if d.punct_hex && next.is_ascii() && !next.is_ascii_alphanumeric() && next != '_' {
        push_hex(out, d.upper_hex, next as u32);
        proof! {
            lemma_piece(Some(d), chars@, i as int, i + 2, before, hex(d.upper_hex, next as u32 as nat));
        }
    } else {
        out.push(chars[i]);
        out.push(next);
        proof! {
            assert(out@ =~= before + chars@.subrange(i as int, i + 2));
            lemma_piece(Some(d), chars@, i as int, i + 2, before, chars@.subrange(i as int, i + 2));
        }
    }
    Ok(i + 2)
}

/// The character at `i`, inside a character class, rewritten: the index after what it read,
/// whether it closed the class, or why RE2 refuses it. `gone` is set once no `:]` is left in
/// the pattern from the cursor on, so no later `[:` looks for one again.
#[verus_spec(r =>
    requires
        d.class_machine,
        i < chars@.len(),
        done(Some(d), chars@, i as int, old(out)@),
        *old(gone) ==> no_posix_end_from(chars@, i as int + 2),
    ensures
        r matches Ok(next) ==> i < next.0 && done(Some(d), chars@, next.0 as int, final(out)@),
        *final(gone) ==> no_posix_end_from(chars@, i as int + 2),
)]
fn class_item(
    chars: &[char],
    i: usize,
    d: Dialect,
    gone: &mut bool,
    out: &mut String,
) -> Result<(usize, bool), Refusal> {
    let len = chars.len();
    let c = chars[i];
    proof_decl! { let ghost before = out@; }
    if c == '[' && i + 1 < len && chars[i + 1] == ':' {
        // A POSIX class `[:alpha:]` inside a class.
        let found = if *gone {
            None
        } else {
            find_posix_end(chars, i + 2)
        };
        if let Some(end) = found {
            let from = if end > i + 2 && chars[i + 2] == '^' {
                i + 3
            } else {
                i + 2
            };
            if d.refuse && all_lower(chars, from, end) && !is_posix_class(chars, from, end) {
                return Err(Refusal::PosixClass(from, end));
            }
            push_chars(out, chars, i, end + 2);
            proof! {
                lemma_piece(Some(d), chars@, i as int, end + 2, before, chars@.subrange(i as int, end + 2));
            }
            return Ok((end + 2, false));
        }
        *gone = true;
        out.push('\\');
        out.push('[');
        proof! {
            assert(out@ =~= before + seq!['\\', chars@[i as int]]);
            lemma_piece(Some(d), chars@, i as int, i + 1, before, seq!['\\', chars@[i as int]]);
        }
    } else if c == '[' || c == '&' || c == '~' {
        // A literal in RE2; nesting or a set operation (`&&`, `~~`) for the `regex` crate.
        push_hex(out, d.upper_hex, c as u32);
        proof! {
            lemma_piece(Some(d), chars@, i as int, i + 1, before, hex(d.upper_hex, c as u32 as nat));
        }
    } else {
        out.push(c);
        proof! {
            assert(out@ =~= before + chars@.subrange(i as int, i + 1));
            lemma_piece(Some(d), chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
        }
    }
    Ok((i + 1, c == ']'))
}

/// The group, or the flags, that `(?` opens at `i`, rewritten: the index after what it read, or
/// why RE2 refuses it. A named group adds its name to `names`, and a group one to `depth`.
#[verus_spec(r =>
    requires
        d.refuse,
        i + 1 < chars@.len(),
        chars@[i as int] == '(',
        chars@[i + 1] == '?',
        *old(depth) <= MAX_DEPTH,
        names_within(old(names)@, chars@.len() as int),
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i < j && done(Some(d), chars@, j as int, final(out)@),
        *final(depth) <= MAX_DEPTH,
        names_within(final(names)@, chars@.len() as int),
)]
#[expect(
    clippy::collapsible_if,
    reason = "one branch per kind of group, as RE2 reads them"
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the contract reads `d`")
)]
fn group(
    chars: &[char],
    i: usize,
    d: Dialect,
    names: &mut Vec<(usize, usize)>,
    depth: &mut u32,
    out: &mut String,
) -> Result<usize, Refusal> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    let has_a0 = i + 2 < len;
    let a0 = if has_a0 { chars[i + 2] } else { '\0' };
    let has_a1 = len - i > 3;
    let a1 = if has_a1 { chars[i + 3] } else { '\0' };
    if has_a0 && (a0 == '=' || a0 == '!' || (a0 == '<' && has_a1 && (a1 == '=' || a1 == '!'))) {
        return Err(Refusal::LookAround);
    }
    if has_a0 && a0 == '>' {
        return Err(Refusal::AtomicGroup);
    }
    if has_a0 && (a0 == '<' || (a0 == 'P' && has_a1 && a1 == '<')) {
        // A named group: RE2 takes `[A-Za-z0-9_]+`, once each; the `regex` crate wants a
        // letter or `_` first, so it gets `n_`.
        let start = if a0 == '<' { i + 3 } else { i + 4 };
        let Some(close) = find_char(chars, start, '>') else {
            return Err(Refusal::GroupName(start, start));
        };
        if !is_group_name(chars, start, close) {
            return Err(Refusal::GroupName(start, close));
        }
        if named_before(chars, names, start, close) {
            return Err(Refusal::DuplicateGroupName(start, close));
        }
        out.push('(');
        out.push('?');
        out.push('P');
        out.push('<');
        out.push('n');
        out.push('_');
        proof! {
            let piece = chars@.subrange(i as int, start as int);
            if a0 == '<' {
                assert(piece =~= seq!['(', '?', '<']);
            } else {
                assert(piece =~= seq!['(', '?', 'P', '<']);
            }
            assert(out@ =~= before + seq!['(', '?', 'P', '<', 'n', '_']);
            lemma_piece(Some(d), chars@, i as int, start as int, before, seq!['(', '?', 'P', '<', 'n', '_']);
        }
        proof_decl! { let ghost was = out@; }
        push_chars(out, chars, start, close + 1);
        proof! {
            lemma_piece(Some(d), chars@, start as int, close + 1, was, chars@.subrange(start as int, close + 1));
        }
        proof_decl! { let ghost named = names@; }
        names.push((start, close));
        proof! {
            assert forall|n: int| 0 <= n < names@.len() implies #[trigger] names@[n].0
                <= names@[n].1 <= chars@.len() by {
                assert(named.len() + 1 == names@.len());
                if n < named.len() {
                    assert(names@[n] == named[n]);
                }
            }
            assert(names_within(names@, chars@.len() as int));
        }
        if *depth >= MAX_DEPTH {
            return Err(Refusal::TooDeep);
        }
        *depth += 1;
        return Ok(close + 1);
    }
    // Flags: `(?i)`, `(?i-s:`; names and groups pass through.
    let mut j = i + 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 2 <= j <= len == chars@.len(),
            names_within(names@, chars@.len() as int),
        decreases len - j,
    ))]
    while j < len && (chars[j].is_ascii_alphabetic() || chars[j] == '-') {
        j += 1;
    }
    if j > i + 2 && j < len && (chars[j] == ':' || chars[j] == ')') && chars[i + 2] != 'P' {
        if let Some(bad) = bad_flag(chars, i + 2, j) {
            return Err(Refusal::Flag(bad));
        }
    }
    if j < len && chars[j] == ')' {
        // `(?i)`: flags from here on, not a group.
        push_chars(out, chars, i, j + 1);
        proof! {
            lemma_piece(Some(d), chars@, i as int, j + 1, before, chars@.subrange(i as int, j + 1));
        }
        return Ok(j + 1);
    }
    if *depth >= MAX_DEPTH {
        return Err(Refusal::TooDeep);
    }
    *depth += 1;
    out.push('(');
    proof! {
        assert(out@ =~= before + chars@.subrange(i as int, i + 1));
        lemma_piece(Some(d), chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
    }
    Ok(i + 1)
}

/// The `[` at `i`, written; for a dialect that reads classes, with the `^` and the literal `]`
/// that may follow it. The index after what it read.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '[',
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        i < r && done(Some(d), chars@, r as int, final(out)@),
)]
fn open_class(chars: &[char], i: usize, d: Dialect, out: &mut String) -> usize {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    out.push('[');
    proof! {
        assert(out@ =~= before + chars@.subrange(i as int, i + 1));
        lemma_piece(Some(d), chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
    }
    let mut i = i + 1;
    if d.class_machine {
        // `[]` and `[^]` start with a literal `]`.
        if i < len && chars[i] == '^' {
            proof_decl! { let ghost was = out@; }
            out.push('^');
            proof! {
                assert(out@ =~= was + chars@.subrange(i as int, i + 1));
                lemma_piece(Some(d), chars@, i as int, i + 1, was, chars@.subrange(i as int, i + 1));
            }
            i += 1;
        }
        if i < len && chars[i] == ']' {
            proof_decl! { let ghost was = out@; }
            out.push('\\');
            out.push(']');
            proof! {
                assert(out@ =~= was + seq!['\\', chars@[i as int]]);
                lemma_piece(Some(d), chars@, i as int, i + 1, was, seq!['\\', chars@[i as int]]);
            }
            i += 1;
        }
    }
    i
}

/// The repetition operator `*`, `+` or `?` at `i`, and a lazy `?` after it, written; or why RE2
/// refuses it (after a repetition). The index after what it read.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i < j && done(Some(d), chars@, j as int, final(out)@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the contract reads `d`")
)]
fn operator(
    chars: &[char],
    i: usize,
    d: Dialect,
    repeated: bool,
    out: &mut String,
) -> Result<usize, Refusal> {
    let len = chars.len();
    let c = chars[i];
    proof_decl! { let ghost before = out@; }
    if repeated {
        if c == '+' {
            return Err(Refusal::PossessiveQuantifier);
        }
        return Err(Refusal::BadRepetition(c));
    }
    out.push(c);
    proof! {
        assert(out@ =~= before + chars@.subrange(i as int, i + 1));
        lemma_piece(Some(d), chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
    }
    let mut i = i + 1;
    if i < len && chars[i] == '?' {
        proof_decl! { let ghost was = out@; }
        out.push('?');
        proof! {
            assert(out@ =~= was + chars@.subrange(i as int, i + 1));
            lemma_piece(Some(d), chars@, i as int, i + 1, was, chars@.subrange(i as int, i + 1));
        }
        i += 1;
    }
    Ok(i)
}

/// The `{` at `i` outside a class: a repetition `{n}`, `{n,}` or `{n,m}` (and a lazy `?`, for
/// a dialect that refuses a repetition of a repetition) written as it is, or a literal `{` written
/// `\{`. The index after what it read, and whether it was a repetition. A dialect that refuses
/// also keeps the product of the counts nested around the last item (`last`) and the largest in
/// the group (`widest`), and refuses a product over [`MAX_REPEAT`]. `hidden`: the `{` is inside
/// RE2's class (a dialect that reads no classes), so it repeats nothing and is not counted.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '{',
        done(Some(d), chars@, i as int, old(out)@),
        *old(last) <= MAX_REPEAT,
        *old(widest) <= MAX_REPEAT,
    ensures
        r matches Ok(next) ==> i < next.0 && done(Some(d), chars@, next.0 as int, final(out)@),
        *final(last) <= MAX_REPEAT,
        *final(widest) <= MAX_REPEAT,
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the reader's state: the cursor's flags, the product and the output"
)]
fn counted(
    chars: &[char],
    i: usize,
    repeated: bool,
    hidden: bool,
    d: Dialect,
    last: &mut u32,
    widest: &mut u32,
    out: &mut String,
) -> Result<(usize, bool), Refusal> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    let Some((end, low, high)) = repetition_at(chars, i) else {
        out.push('\\');
        out.push('{');
        proof! {
            assert(out@ =~= before + seq!['\\', chars@[i as int]]);
            lemma_piece(Some(d), chars@, i as int, i + 1, before, seq!['\\', chars@[i as int]]);
        }
        // A literal `{` is an item that is not a repetition: the counts before it are not
        // nested in what follows (`a{500}{{3}`).
        *last = 1;
        return Ok((i + 1, false));
    };
    // RE2 takes no count with a leading zero (`{01}`, `{1,02}`): the braces are literals there,
    // so they repeat nothing and are not repeated (the output is unchanged: `regex-syntax`
    // reads the count).
    if !hidden && leading_zero(chars, i, end) {
        push_chars(out, chars, i, end);
        proof! {
            lemma_piece(Some(d), chars@, i as int, end as int, before, chars@.subrange(i as int, end as int));
        }
        *last = 1;
        return Ok((end, false));
    }
    if d.stacked && repeated && !hidden {
        return Err(Refusal::BadRepetition('{'));
    }
    if d.counts && !hidden {
        let too_high = match high {
            Some(h) => h > MAX_REPEAT,
            None => false,
        };
        if low > MAX_REPEAT || too_high {
            return Err(Refusal::RepetitionTooLarge);
        }
        // RE2 also bounds the product of the counts a repetition is nested in (its
        // `RepetitionWalker`): this count is the largest the repetition can repeat, or the
        // smallest when there is no largest.
        let times = match high {
            Some(h) => h,
            None => low,
        };
        let Some(p) = product(*last, times) else {
            return Err(Refusal::RepetitionTooLarge);
        };
        *last = p;
        if p > *widest {
            *widest = p;
        }
    }
    push_chars(out, chars, i, end);
    proof! {
        lemma_piece(Some(d), chars@, i as int, end as int, before, chars@.subrange(i as int, end as int));
    }
    let mut i = end;
    if d.stacked && i < len && chars[i] == '?' {
        proof_decl! { let ghost was = out@; }
        out.push('?');
        proof! {
            assert(out@ =~= was + chars@.subrange(i as int, i + 1));
            lemma_piece(Some(d), chars@, i as int, i + 1, was, chars@.subrange(i as int, i + 1));
        }
        i += 1;
    }
    Ok((i, true))
}

/// Whether a count in `chars[from..to]` (`{n}`, `{n,}`, `{n,m}`) starts with a `0` that another
/// digit follows, which RE2 does not take for a count.
#[verus_spec(
    requires
        to <= chars@.len(),
)]
fn leading_zero(chars: &[char], from: usize, to: usize) -> bool {
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= chars@.len(),
        decreases to - k,
    ))]
    while k < to && to - k > 2 {
        if (chars[k] == '{' || chars[k] == ',')
            && chars[k + 1] == '0'
            && chars[k + 2].is_ascii_digit()
        {
            return true;
        }
        k += 1;
    }
    false
}

/// A group opens: its enclosing group's products are set aside, the group's start at 1.
#[verus_spec(
    requires
        pairs_ok(old(stack)@),
        *old(last) <= MAX_REPEAT,
        *old(widest) <= MAX_REPEAT,
    ensures
        pairs_ok(final(stack)@),
        *final(last) == 1,
        *final(widest) == 1,
)]
fn open_group(last: &mut u32, widest: &mut u32, stack: &mut Vec<(u32, u32)>) {
    proof_decl! { let ghost was = stack@; }
    stack.push((*last, *widest));
    proof! {
        assert forall|k: int| 0 <= k < stack@.len() implies
            (#[trigger] stack@[k]).0 <= MAX_REPEAT && stack@[k].1 <= MAX_REPEAT by {
            if k < was.len() {
                assert(stack@[k] == was[k]);
            }
        }
    }
    *last = 1;
    *widest = 1;
}

/// A group closes: it is the item the enclosing group may repeat, with the largest product
/// inside it. A `)` that closes no group is an item with no repetitions in it.
#[verus_spec(
    requires
        pairs_ok(old(stack)@),
        *old(last) <= MAX_REPEAT,
        *old(widest) <= MAX_REPEAT,
    ensures
        pairs_ok(final(stack)@),
        *final(last) <= MAX_REPEAT,
        *final(widest) <= MAX_REPEAT,
)]
fn close_group(last: &mut u32, widest: &mut u32, stack: &mut Vec<(u32, u32)>) {
    let closed = *widest;
    proof_decl! { let ghost was = stack@; }
    match stack.pop() {
        Some((_, parent)) => {
            proof! {
                assert forall|k: int| 0 <= k < stack@.len() implies
                    (#[trigger] stack@[k]).0 <= MAX_REPEAT && stack@[k].1 <= MAX_REPEAT by {
                    assert(stack@[k] == was[k]);
                }
            }
            *last = closed;
            *widest = if closed > parent { closed } else { parent };
        }
        None => {
            *last = 1;
        }
    }
}

/// The character at `i`, written as it is, or as the code point `]` and `}` are outside a
/// class. The index after it.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        i < r && done(Some(d), chars@, r as int, final(out)@),
)]
fn plain(chars: &[char], i: usize, d: Dialect, out: &mut String) -> usize {
    let c = chars[i];
    proof_decl! { let ghost before = out@; }
    if d.close_hex && (c == ']' || c == '}') {
        // Literals in RE2 outside a class.
        push_hex(out, d.upper_hex, c as u32);
        proof! {
            lemma_piece(Some(d), chars@, i as int, i + 1, before, hex(d.upper_hex, c as u32 as nat));
        }
    } else {
        out.push(c);
        proof! {
            assert(out@ =~= before + chars@.subrange(i as int, i + 1));
            lemma_piece(Some(d), chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
        }
    }
    i + 1
}

/// `pattern` (its characters) as the `regex` crate's parser reads the same RE2 syntax, by
/// `d`'s reading, written to `out`; or, for a dialect that refuses, why RE2 refuses it.
///
/// Proved (#2647, #4121): no pattern panics it: every index stays inside the pattern, every
/// count fits, and the cursor only moves forward (over characters, so it is always on a char
/// boundary of the text). When it takes the pattern, `out` is the pattern rewritten piece by
/// piece (`rewrites`): every character is kept, as itself, escaped with a backslash, or as
/// `\x{its code point}`, but for the syntax that names no character of its own.
#[verus_spec(r =>
    requires
        old(out)@.len() == 0,
    ensures
        r is Ok ==> rewrites(Some(d), chars@, final(out)@),
)]
#[expect(
    clippy::too_many_lines,
    reason = "one branch per kind of token, as RE2 reads them"
)]
pub fn rewrite(chars: &[char], d: Dialect, out: &mut String) -> Result<(), Refusal> {
    let len = chars.len();
    let mut i = 0;
    // Inside a character class (a dialect without `class_machine` only tracks `[` and `]`).
    let mut in_class = false;
    // The last item was a repetition operator (`*`, `+`, `?`, `{n,m}`).
    let mut repeated = false;
    // A dialect that reads no classes (its output only tracks `[` and `]`) still needs to know
    // where RE2's class ends, for what it refuses: the index after the `]` that closes the
    // class opened last. Nothing is refused before it (`[]a**]`, `[[:alpha:]+*]` are classes),
    // and the output never depends on it. Exabeam reads its classes: its `class_end` stays 0.
    let mut class_end = 0usize;
    // No `:]` is left at or after this index: `class_close`'s memo.
    let mut none_from = len;
    let mut depth = 0u32;
    let mut names: Vec<(usize, usize)> = Vec::new();
    // For a dialect that refuses: the product of the counts nested around the last item, the
    // largest in the group, and the enclosing groups' pair of the two (RE2 bounds the product
    // of nested counts by `MAX_REPEAT`).
    let mut last = 1u32;
    let mut widest = 1u32;
    let mut stack: Vec<(u32, u32)> = Vec::new();
    // No `:]` is left in the pattern past the cursor.
    let mut gone = false;
    proof! {
        lemma_rewrites_empty(Some(d));
        assert(chars@.take(0) =~= Seq::<char>::empty());
        assert(out@ =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == chars@.len(),
            i <= len,
            done(Some(d), chars@, i as int, out@),
            depth <= MAX_DEPTH,
            names_within(names@, len as int),
            last <= MAX_REPEAT,
            widest <= MAX_REPEAT,
            pairs_ok(stack@),
            gone ==> no_posix_end_from(chars@, i as int + 2),
            class_end <= len,
            no_posix_end_from(chars@, none_from as int),
        decreases len - i,
    ))]
    while i < len {
        let c = chars[i];
        if c == '\\' {
            i = escape(chars, i, in_class, d, out)?;
            repeated = false;
            last = 1;
        } else if d.class_machine && in_class {
            let (next, closes) = class_item(chars, i, d, &mut gone, out)?;
            i = next;
            in_class = !closes;
        } else if c == '[' {
            in_class = true;
            if !d.class_machine && i >= class_end {
                class_end = class_close(chars, i, &mut none_from);
            }
            i = open_class(chars, i, d, out);
            repeated = false;
            last = 1;
        } else if !d.class_machine && c == ']' {
            // A dialect that reads no classes: any `]` ends the class it thinks it is in.
            in_class = false;
            i = plain(chars, i, d, out);
            repeated = false;
            last = 1;
        } else if d.stacked && i >= class_end && (c == '*' || c == '+' || c == '?') {
            i = operator(chars, i, d, repeated, out)?;
            repeated = true;
        } else if d.refuse && c == '(' && i + 1 < len && chars[i + 1] == '?' {
            let was = depth;
            i = group(chars, i, d, &mut names, &mut depth, out)?;
            repeated = false;
            if depth > was && d.counts {
                // A group opened; `(?i)` sets flags and opens none.
                open_group(&mut last, &mut widest, &mut stack);
            }
        } else if c == '{' && !in_class {
            // Inside RE2's class a count is a character: it repeats nothing.
            let hidden = i < class_end;
            let (next, found) =
                counted(chars, i, repeated, hidden, d, &mut last, &mut widest, out)?;
            i = next;
            repeated = found && d.stacked && !hidden;
        } else {
            // Inside RE2's class (a dialect that reads no classes) a parenthesis is a character.
            if i >= class_end {
                if c == '(' {
                    if d.refuse {
                        if depth >= MAX_DEPTH {
                            return Err(Refusal::TooDeep);
                        }
                        depth += 1;
                    }
                    if d.counts {
                        open_group(&mut last, &mut widest, &mut stack);
                    }
                } else if c == ')' {
                    if d.refuse {
                        depth = if depth > 0 { depth - 1 } else { 0 };
                    }
                    if d.counts {
                        close_group(&mut last, &mut widest, &mut stack);
                    }
                } else {
                    last = 1;
                }
            }
            i = plain(chars, i, d, out);
            repeated = false;
        }
    }
    proof! {
        assert(chars@.take(len as int) =~= chars@);
    }
    Ok(())
}

verus! {

/// Every pair on the stack of enclosing groups is within RE2's bound.
pub open spec fn pairs_ok(s: Seq<(u32, u32)>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).0 <= MAX_REPEAT && s[k].1 <= MAX_REPEAT
}

/// The upper-case or lower-case hex digit of `d`.
pub open spec fn hex_digit(upper: bool, d: nat) -> char {
    if d < 10 {
        ((48 + d) as u8) as char
    } else if upper {
        ((55 + d) as u8) as char
    } else {
        ((87 + d) as u8) as char
    }
}

/// The hex digits of `v`, without leading zeros.
pub open spec fn hex_digits(upper: bool, v: nat) -> Seq<char>
    decreases v,
{
    if v < 16 {
        seq![hex_digit(upper, v)]
    } else {
        hex_digits(upper, v / 16).push(hex_digit(upper, v % 16))
    }
}

/// `\x{H}`: the code point `v` as the `regex` crate reads it, `H` its hex digits.
pub open spec fn hex(upper: bool, v: nat) -> Seq<char> {
    seq!['\\', 'x', '{'] + hex_digits(upper, v) + seq!['}']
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

/// An octal escape RE2 reads: a backslash and one to three octal digits that are `\0`, or two
/// or three of them (a single non-zero digit is a back-reference).
pub open spec fn is_octal_escape(piece: Seq<char>) -> bool {
    &&& 2 <= piece.len() <= 4
    &&& piece[0] == '\\'
    &&& forall|k: int| 1 <= k < piece.len() ==> is_octal(#[trigger] piece[k])
    &&& piece[1] == '0' || piece.len() > 2
}

/// Whether `regex-syntax` escapes `c` as a literal (`regex_syntax::is_meta_character`).
pub open spec fn meta(c: char) -> bool {
    matches!(
        c,
        '\\' | '.' | '+' | '*' | '?' | '(' | ')' | '|' | '[' | ']' | '{' | '}' | '^' | '$' | '#'
            | '&' | '-' | '~'
    )
}

/// A `\Q` run's characters `q` as the dialect `d` writes them: each after a backslash when
/// `regex-syntax` escapes it (`quote_meta`), or as its code point (`\x{H}`).
pub open spec fn quoted(d: Dialect, q: Seq<char>) -> Seq<char>
    decreases q.len(),
{
    if q.len() == 0 {
        Seq::empty()
    } else {
        quoted(d, q.drop_last()) + quoted_char(d, q.last())
    }
}

/// One character of a `\Q` run, as `d` writes it.
pub open spec fn quoted_char(d: Dialect, c: char) -> Seq<char> {
    if d.quote_meta {
        if meta(c) {
            seq!['\\', c]
        } else {
            seq![c]
        }
    } else {
        hex(d.upper_hex, c as u32 as nat)
    }
}

/// What the rewrite of the dialect `d` writes for a piece of the pattern, and nothing else:
/// - the piece as written;
/// - a `{` that starts no repetition after a backslash (`\{`), and for a dialect that reads
///   classes, `[` and `]` (`\[`, `\]`);
/// - for a dialect that reads classes or writes `]` and `}` as code points, one character as
///   its code point (`]` as `\x{5D}`, with `d`'s hex digits);
/// - for `punct_hex`, an escaped character as its code point (`\.` as `\x{2E}`);
/// - for `slash`, `\/` as `/`; for `any_byte`, `\C` as `.`;
/// - an octal escape as the code point it names (`\012` as `\x{A}`);
/// - a `\Q` run (the `\Q`, the characters, and `\E` unless the pattern ends first) as its
///   characters written one by one (`quoted`);
/// - for a dialect that refuses, `(?P<n_` for the opening `(?<` or `(?P<` of a named group,
///   whose name the `regex` crate wants to start with a letter.
///
/// No branch leaves the output free: each says exactly what is written. It is as strong as the
/// two specifications this one replaces (Exabeam's and YARA-L's, #2647), for each dialect.
pub open spec fn renders_dialect(d: Dialect, piece: Seq<char>, out: Seq<char>) -> bool {
    ||| out == piece
    ||| piece.len() == 1 && piece[0] == '{' && out == seq!['\\', '{']
    ||| d.class_machine && piece.len() == 1 && (piece[0] == '[' || piece[0] == ']') && out == seq![
        '\\',
        piece[0],
    ]
    ||| (d.class_machine || d.close_hex) && piece.len() == 1 && out == hex(
        d.upper_hex,
        piece[0] as u32 as nat,
    )
    ||| d.punct_hex && piece.len() == 2 && piece[0] == '\\' && out == hex(
        d.upper_hex,
        piece[1] as u32 as nat,
    )
    ||| d.slash && piece == seq!['\\', '/'] && out == seq!['/']
    ||| d.any_byte && piece == seq!['\\', 'C'] && out == seq!['.']
    ||| is_octal_escape(piece) && out == hex(d.upper_hex, octal(piece.drop_first()))
    ||| exists|q: Seq<char>|
        (piece == seq!['\\', 'Q'] + q || piece == seq!['\\', 'Q'] + q + seq!['\\', 'E'])
            && #[trigger] quoted(d, q) == out
    ||| d.refuse && (piece == seq!['(', '?', '<'] || piece == seq!['(', '?', 'P', '<']) && out
        == seq!['(', '?', 'P', '<', 'n', '_']
}

/// What a reader writes for a piece, before the flag groups the strict reader sets aside:
/// `Some(d)` is `rewrite` under `d`, `None` the strict reader (`strict::renders_strict`).
pub open spec fn renders_base(m: Option<Dialect>, piece: Seq<char>, out: Seq<char>) -> bool {
    match m {
        Some(d) => renders_dialect(d, piece, out),
        None => renders_strict(piece, out),
    }
}

/// `renders_base`; and for the strict reader the flag groups it had set aside written after it
/// (`(?i)` waits for the repetition that follows it, and for the next token that is none).
/// `rewrite` sets none aside.
pub open spec fn renders(m: Option<Dialect>, piece: Seq<char>, out: Seq<char>) -> bool {
    match m {
        Some(d) => renders_dialect(d, piece, out),
        None => exists|o: Seq<char>, post: Seq<char>|
            #![trigger renders_strict(piece, o), flag_text(post)]
            out == o + post && flag_text(post) && renders_strict(piece, o),
    }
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

/// `out` is `pattern` rewritten piece by piece: the pieces `ps` make up the pattern, and `os`,
/// what the rewrite writes for each, the output.
pub open spec fn rewritten_by(
    m: Option<Dialect>,
    ps: Seq<Seq<char>>,
    os: Seq<Seq<char>>,
    pattern: Seq<char>,
    out: Seq<char>,
) -> bool {
    &&& ps.len() == os.len()
    &&& concat(ps) == pattern
    &&& concat(os) == out
    &&& forall|k: int| 0 <= k < ps.len() ==> renders(m, #[trigger] ps[k], os[k])
}

/// `out` is `pattern` rewritten, piece by piece (`renders`): every character of the pattern
/// is kept, as itself, escaped, or as its code point, but for the syntax that names no
/// character of its own (an octal escape, a `\Q` run's `\Q` and `\E`, a named group's opening).
pub open spec fn rewrites(m: Option<Dialect>, pattern: Seq<char>, out: Seq<char>) -> bool {
    exists|ps: Seq<Seq<char>>, os: Seq<Seq<char>>| #[trigger] rewritten_by(m, ps, os, pattern, out)
}

/// What a step of the rewrite needs of the pattern before `i` and the output: the one is the
/// other rewritten.
pub open spec fn done(m: Option<Dialect>, chars: Seq<char>, i: int, out: Seq<char>) -> bool {
    0 <= i <= chars.len() && rewrites(m, chars.take(i), out)
}

/// Every name span in `names` lies inside a pattern of `len` characters.
pub open spec fn names_within(names: Seq<(usize, usize)>, len: int) -> bool {
    forall|n: int| 0 <= n < names.len() ==> #[trigger] names[n].0 <= names[n].1 <= len
}

/// The first index at or after `from` that holds `c`, or the length when there is none: what
/// `find_char` finds.
pub open spec fn find_from(chars: Seq<char>, from: int, c: char) -> int
    decreases chars.len() - from,
{
    if from >= chars.len() {
        chars.len() as int
    } else if chars[from] == c {
        from
    } else {
        find_from(chars, from + 1, c)
    }
}

/// The first `:]` at or after `from`, or the length when there is none: what `find_posix_end`
/// finds.
pub open spec fn posix_from(chars: Seq<char>, from: int) -> int
    decreases chars.len() - from,
{
    if from + 1 >= chars.len() {
        chars.len() as int
    } else if chars[from] == ':' && chars[from + 1] == ']' {
        from
    } else {
        posix_from(chars, from + 1)
    }
}

/// No `:]` at or after `from`: a search for the end of a POSIX class name finds none.
pub open spec fn no_posix_end_from(chars: Seq<char>, from: int) -> bool {
    forall|k: int|
        from <= k && k + 1 < chars.len() ==> !(#[trigger] chars[k] == ':' && chars[k + 1] == ']')
}

/// The empty pattern is the empty output.
proof fn lemma_rewrites_empty(m: Option<Dialect>)
    ensures
        rewrites(m, Seq::empty(), Seq::empty()),
{
    let ps = Seq::<Seq<char>>::empty();
    assert(rewritten_by(m, ps, ps, Seq::empty(), Seq::empty()));
}

/// A piece written as `renders_base` has it is rendered.
pub proof fn lemma_base_renders(m: Option<Dialect>, piece: Seq<char>, o: Seq<char>)
    requires
        renders_base(m, piece, o),
    ensures
        renders(m, piece, o),
{
    if m is None {
        assert(o == o + Seq::<char>::empty());
        assert(flag_text(Seq::<char>::empty()));
    }
}

/// A rewritten pattern and one more piece, rendered.
pub proof fn lemma_rewrites_step(
    m: Option<Dialect>,
    pattern: Seq<char>,
    out: Seq<char>,
    piece: Seq<char>,
    o: Seq<char>,
)
    requires
        rewrites(m, pattern, out),
        renders(m, piece, o),
    ensures
        rewrites(m, pattern + piece, out + o),
{
    let (ps, os) = choose|ps: Seq<Seq<char>>, os: Seq<Seq<char>>| #[trigger]
        rewritten_by(m, ps, os, pattern, out);
    let (ps2, os2) = (ps.push(piece), os.push(o));
    assert(ps2.drop_last() =~= ps);
    assert(os2.drop_last() =~= os);
    assert forall|k: int| 0 <= k < ps2.len() implies renders(m, #[trigger] ps2[k], os2[k]) by {
        if k < ps.len() {
            assert(ps2[k] == ps[k] && os2[k] == os[k]);
        }
    }
    assert(rewritten_by(m, ps2, os2, pattern + piece, out + o));
}

/// The rewrite of `chars[..i]` and the piece `chars[i..j]`, rendered as `o`.
pub proof fn lemma_piece(
    m: Option<Dialect>,
    chars: Seq<char>,
    i: int,
    j: int,
    out: Seq<char>,
    o: Seq<char>,
)
    requires
        0 <= i <= j <= chars.len(),
        rewrites(m, chars.take(i), out),
        renders_base(m, chars.subrange(i, j), o),
    ensures
        rewrites(m, chars.take(j), out + o),
{
    lemma_base_renders(m, chars.subrange(i, j), o);
    lemma_rewrites_step(m, chars.take(i), out, chars.subrange(i, j), o);
    assert(chars.take(i) + chars.subrange(i, j) =~= chars.take(j));
}

} // verus!

#[cfg(test)]
mod tests;
