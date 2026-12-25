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
//! | hex digits of `\x{..}` | upper case | lower case |
//! | `\Q..\E` | each character as `\x{..}` | each character, after a backslash when `regex-syntax` escapes it |
//! | `\C` (any byte) | left for `regex-syntax`, which refuses it | `.` |
//! | `\/` | `\x{2F}` | `/` |
//! | `\` and an ASCII punctuation character | `\x{..}` of it | kept as written (`\.`) |
//! | `]` and `}` outside a class | `\x{5D}`, `\x{7D}` | as written |
//!
//! Both refuse what RE2 refuses before `regex-syntax` reads the pattern ([`Refusal`]: a
//! trailing backslash, back-references, a class name RE2 lacks, `a**`, `a*+`, a count over
//! 1000, look-arounds, atomic groups, group names, depth over 1000, flags outside `imsU`), and
//! [`check`] adds RE2's bound on nested counts (`(a{500}){3}`, [`nested_counts`]). Both read
//! `\p{..}`, `\P{..}` and `\x{..}` with their braces, and a character class as RE2 reads it
//! (the first `]` is a literal, `[` `&` `~` are literals, `[:name:]`). Both turn a `{` that
//! starts no repetition into a literal, and an octal escape into the code point it names.
//! Until #4148 YARA-L's dialect refused nothing, split `\p{L}` from its braces and read no
//! classes: the old reader's bugs, kept so that the move (#4121) changed no output.
//!
//! # What is proved
//!
//! For every pattern and every dialect (`cargo xtask verify`): no pattern panics or overflows
//! the reader (every index stays in the pattern, every count fits, each step moves the cursor
//! on, a character at a time, so always onto a char boundary); and when the reader takes a
//! pattern its output is the pattern rewritten piece by piece (`rewrites`): every character
//! of the pattern is kept, as itself, after a backslash, or as its code point, but for the
//! syntax that names no character of its own (`\Q`, `\E`, an octal escape, a named group's
//! opening). What the reader refuses is the reader's own choice; [`check`]'s bound on nested
//! counts is [`read`]'s, which Verus proves (`products_ok`).

use vstd::prelude::*;

mod strict;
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
    };

    /// YARA-L's regular expressions (Google SecOps compiles them with RE2): RE2's refusals, its
    /// braced escapes and its character classes (#4148).
    pub const YARAL: Dialect = Dialect {
        refuse: true,
        upper_hex: false,
        quote_meta: true,
        braced: true,
        any_byte: true,
        slash: true,
        punct_hex: false,
        class_machine: true,
        close_hex: false,
    };

    /// LEQL's regular expressions (Rapid7: "standard RE2 regex syntax"): RE2's refusals and
    /// reading, `\/` a slash, as YARA-L's.
    pub const LEQL: Dialect = Dialect::YARAL;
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

/// RE2's script names, spelled as RE2 spells them, in byte order (`is_re2_script` searches
/// it). The list is google-re2's: it matches names exactly, so `Latin` is one and `latin`, `Latn`,
/// `Olditalic` and a script newer than RE2's Unicode (`Garay`) are not.
const RE2_SCRIPTS: &[&str] = &[
    "Adlam",
    "Ahom",
    "Anatolian_Hieroglyphs",
    "Arabic",
    "Armenian",
    "Avestan",
    "Balinese",
    "Bamum",
    "Bassa_Vah",
    "Batak",
    "Bengali",
    "Bhaiksuki",
    "Bopomofo",
    "Brahmi",
    "Braille",
    "Buginese",
    "Buhid",
    "Canadian_Aboriginal",
    "Carian",
    "Caucasian_Albanian",
    "Chakma",
    "Cham",
    "Cherokee",
    "Chorasmian",
    "Common",
    "Coptic",
    "Cuneiform",
    "Cypriot",
    "Cypro_Minoan",
    "Cyrillic",
    "Deseret",
    "Devanagari",
    "Dives_Akuru",
    "Dogra",
    "Duployan",
    "Egyptian_Hieroglyphs",
    "Elbasan",
    "Elymaic",
    "Ethiopic",
    "Georgian",
    "Glagolitic",
    "Gothic",
    "Grantha",
    "Greek",
    "Gujarati",
    "Gunjala_Gondi",
    "Gurmukhi",
    "Han",
    "Hangul",
    "Hanifi_Rohingya",
    "Hanunoo",
    "Hatran",
    "Hebrew",
    "Hiragana",
    "Imperial_Aramaic",
    "Inherited",
    "Inscriptional_Pahlavi",
    "Inscriptional_Parthian",
    "Javanese",
    "Kaithi",
    "Kannada",
    "Katakana",
    "Kawi",
    "Kayah_Li",
    "Kharoshthi",
    "Khitan_Small_Script",
    "Khmer",
    "Khojki",
    "Khudawadi",
    "Lao",
    "Latin",
    "Lepcha",
    "Limbu",
    "Linear_A",
    "Linear_B",
    "Lisu",
    "Lycian",
    "Lydian",
    "Mahajani",
    "Makasar",
    "Malayalam",
    "Mandaic",
    "Manichaean",
    "Marchen",
    "Masaram_Gondi",
    "Medefaidrin",
    "Meetei_Mayek",
    "Mende_Kikakui",
    "Meroitic_Cursive",
    "Meroitic_Hieroglyphs",
    "Miao",
    "Modi",
    "Mongolian",
    "Mro",
    "Multani",
    "Myanmar",
    "Nabataean",
    "Nag_Mundari",
    "Nandinagari",
    "New_Tai_Lue",
    "Newa",
    "Nko",
    "Nushu",
    "Nyiakeng_Puachue_Hmong",
    "Ogham",
    "Ol_Chiki",
    "Old_Hungarian",
    "Old_Italic",
    "Old_North_Arabian",
    "Old_Permic",
    "Old_Persian",
    "Old_Sogdian",
    "Old_South_Arabian",
    "Old_Turkic",
    "Old_Uyghur",
    "Oriya",
    "Osage",
    "Osmanya",
    "Pahawh_Hmong",
    "Palmyrene",
    "Pau_Cin_Hau",
    "Phags_Pa",
    "Phoenician",
    "Psalter_Pahlavi",
    "Rejang",
    "Runic",
    "Samaritan",
    "Saurashtra",
    "Sharada",
    "Shavian",
    "Siddham",
    "SignWriting",
    "Sinhala",
    "Sogdian",
    "Sora_Sompeng",
    "Soyombo",
    "Sundanese",
    "Syloti_Nagri",
    "Syriac",
    "Tagalog",
    "Tagbanwa",
    "Tai_Le",
    "Tai_Tham",
    "Tai_Viet",
    "Takri",
    "Tamil",
    "Tangsa",
    "Tangut",
    "Telugu",
    "Thaana",
    "Thai",
    "Tibetan",
    "Tifinagh",
    "Tirhuta",
    "Toto",
    "Ugaritic",
    "Vai",
    "Vithkuqi",
    "Wancho",
    "Warang_Citi",
    "Yezidi",
    "Yi",
    "Zanabazar_Square",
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
    /// A count above [`MAX_REPEAT`].
    RepetitionTooLarge,
    /// Nested counts whose product is above [`MAX_REPEAT`] (`(a{500}){3}`): the span of the
    /// count that goes over ([`nested_counts`]).
    NestedRepetition(usize, usize),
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

/// Whether `chars[from..to]`, the text between the braces of `\p{..}` or after `\p`, is a property
/// RE2 takes: `Any`, one of its general categories (`L`, `Lu`, …) or one of its scripts
/// (`RE2_SCRIPTS`), with an optional leading `^`. Not `Letter`, `Alphabetic`, `sc=Greek`, `greek`
/// or `Latn`.
///
/// Proved: total on every name (the body is `strict::known_property`'s, a verified function),
/// and a name it takes is not empty.
#[verus_spec(r =>
    requires
        from <= to <= chars@.len(),
    ensures
        r ==> from < to,
)]
fn name_known(chars: &[char], from: usize, to: usize) -> bool {
    let from = if from < to && chars[from] == '^' {
        from + 1
    } else {
        from
    };
    strict::known_property(chars, from, to, &mut Re2Scripts)
}

/// RE2's scripts (`RE2_SCRIPTS`), exactly as RE2 spells them, as [`read`] and
/// `strict::known_property` ask for them: `Latin` and `Old_Italic` are scripts, `Latn`, `latin`
/// and `Olditalic` are not.
#[verus_verify]
pub struct Re2Scripts;

#[verus_verify]
impl Scripts for Re2Scripts {
    fn known(&mut self, chars: &[char], from: usize, to: usize) -> bool {
        is_re2_script(chars, from, to)
    }
}

/// Whether `chars[from..to]` is one of `RE2_SCRIPTS`: a lookup in a table, uninterpreted in the
/// proofs (its answer only picks whether a name is refused).
#[verus_verify(external_body)]
fn is_re2_script(chars: &[char], from: usize, to: usize) -> bool {
    chars.get(from..to).is_some_and(|name| {
        RE2_SCRIPTS
            .binary_search_by(|script| script.chars().cmp(name.iter().copied()))
            .is_ok()
    })
}

/// [`name_known`] of a whole name.
#[cfg(test)]
fn property(name: &[char]) -> bool {
    name_known(name, 0, name.len())
}

/// Where a `\Q` run ends: the index after the first `\E` at or after `from`, or the length when
/// there is none (RE2 quotes to the end of the pattern then).
#[verus_spec(r =>
    requires
        from <= chars@.len(),
    ensures
        from <= r <= chars@.len(),
)]
fn after_quote(chars: &[char], from: usize) -> usize {
    let len = chars.len();
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= k <= len,
            len == chars@.len(),
        decreases len - k,
    ))]
    while k < len {
        if chars[k] == '\\' && len - k >= 2 && chars[k + 1] == 'E' {
            return k + 2;
        }
        k += 1;
    }
    len
}

/// The first `\p{..}`, `\P{..}` or `\pX` of `chars` whose name RE2 lacks, as the
/// span `(from, to)` of the escape as written (character offsets). RE2's names are `Any`, its
/// general categories and its scripts, each spelled exactly as RE2 spells it, with an optional
/// leading `^`. An escaped backslash and a `\Q..\E` run hold none; a `\p{` without its `}` and a `\p` that ends the pattern are left to
/// the host's parser.
///
/// Proved, for every pattern: no panic or overflow, one pass, and a span is
/// `from < to <= chars.len()`, starts at the backslash of a `\p` or `\P`, and is at least three
/// characters (`\pX`).
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Some(span) ==> span.0 + 3 <= span.1 <= chars@.len()
            && chars@[span.0 as int] == '\\'
            && (chars@[span.0 as int + 1] == 'p' || chars@[span.0 as int + 1] == 'P'),
)]
pub fn unknown_property(chars: &[char]) -> Option<(usize, usize)> {
    let len = chars.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len,
            len == chars@.len(),
        decreases len - i,
    ))]
    while i < len {
        if chars[i] != '\\' {
            i += 1;
        } else if len - i < 3 {
            // `\pX` is the shortest property: a shorter escape ends the pattern without one.
            return None;
        } else if chars[i + 1] == 'Q' {
            i = after_quote(chars, i + 2);
        } else if chars[i + 1] == 'p' || chars[i + 1] == 'P' {
            // The name and the index after the escape.
            let (from, to, end);
            if chars[i + 2] == '{' {
                let Some(close) = find_char(chars, i + 3, '}') else {
                    i += 2;
                    continue;
                };
                from = i + 3;
                to = close;
                end = close + 1;
            } else {
                from = i + 2;
                to = i + 3;
                end = i + 3;
            }
            if !name_known(chars, from, to) {
                return Some((i, end));
            }
            i = end;
        } else {
            i += 2;
        }
    }
    None
}

/// `rust` with each `\p{^X}` written `\P{X}` and each `\P{^X}` `\p{X}`: RE2 negates a property
/// that way, `regex-syntax` does not read the `^`. An escaped backslash is skipped, and so is a
/// `\Q..\E` run. Not proved: it indexes nothing (it copies a character at a time and
/// computes no offset), and what it writes is a test's to hold. A pattern with no `{^` is
/// returned as it is, without a copy.
#[must_use]
pub fn negations_flipped(rust: &str) -> std::borrow::Cow<'_, str> {
    if !rust.contains("{^") {
        return std::borrow::Cow::Borrowed(rust);
    }
    let mut out = String::with_capacity(rust.len());
    let mut chars = rust.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(c);
        if c != '\\' {
            continue;
        }
        let Some(next) = chars.next() else { break };
        if next == 'Q' {
            out.push(next);
            while let Some(q) = chars.next() {
                out.push(q);
                if q == '\\' && chars.next_if_eq(&'E').is_some() {
                    out.push('E');
                    break;
                }
            }
        } else if (next == 'p' || next == 'P') && chars.clone().take(2).eq(['{', '^']) {
            chars.next();
            chars.next();
            out.push(if next == 'p' { 'P' } else { 'p' });
            out.push('{');
        } else {
            out.push(next);
        }
    }
    std::borrow::Cow::Owned(out)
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
    while chars.len().saturating_sub(at) >= 2 {
        if chars[at] == ':' && chars[at + 1] == ']' {
            return Some(at);
        }
        at += 1;
    }
    None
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
#[verus_spec(r =>
    requires
        from <= to <= chars@.len(),
        names_within(names@, chars@.len() as int),
    ensures
        r == name_taken(chars@, names@, from as int, to as int),
)]
fn named_before(chars: &[char], names: &[(usize, usize)], from: usize, to: usize) -> bool {
    proof_decl! { let ghost name = chars@.subrange(from as int, to as int); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= chars@.len(),
            names_within(names@, chars@.len() as int),
            name == chars@.subrange(from as int, to as int),
            n <= names@.len(),
            forall|m: int| 0 <= m < n ==> #[trigger] name_at(chars@, names@[m]) != name,
        decreases names@.len() - n,
    ))]
    while n < names.len() {
        let (a, b) = names[n];
        proof_decl! { let ghost other = name_at(chars@, names@[n as int]); }
        if b - a == to - from {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= k <= to - from,
                    b - a == to - from,
                    a <= b <= chars@.len(),
                    from <= to <= chars@.len(),
                    forall|m: int| 0 <= m < k ==> #[trigger] chars@[a + m] == chars@[from + m],
                decreases to - from - k,
            ))]
            while k < to - from && chars[a + k] == chars[from + k] {
                k += 1;
            }
            if k == to - from {
                proof! {
                    assert forall|m: int| 0 <= m < other.len() implies other[m] == name[m] by {
                        assert(chars@[a + m] == chars@[from + m]);
                    }
                    assert(other =~= name);
                }
                return true;
            }
            proof! { assert(other[k as int] != name[k as int]); }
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
    // Saturating: a value past `u32::MAX` stays at it, every digit after too.
    let mut value: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= chars@.len(),
        decreases chars@.len() - at,
    ))]
    while at < chars.len() && chars[at].is_ascii_digit() {
        let d = chars[at] as u32 - '0' as u32;
        value = value.saturating_mul(10).saturating_add(d);
        at += 1;
    }
    if at == from {
        (at, None)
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

/// Whether RE2 reads every count of the repetition from `at` to `end` as a number: its
/// `ParseInteger` takes at most nine digits and no leading zero, so `a{01}` and `a{1234567890}`
/// are a literal `{` to RE2, not a count.
#[verus_spec(
    requires
        at < end <= chars@.len(),
)]
fn re2_counts(chars: &[char], at: usize, end: usize) -> bool {
    let mut k = at + 1;
    let mut run: usize = 0;
    let mut zero = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < end <= chars@.len(),
            at + 1 <= k <= end,
            run <= k,
        decreases end - k,
    ))]
    while k < end {
        if chars[k].is_ascii_digit() {
            if run == 0 {
                zero = chars[k] == '0';
            } else if zero || run >= 9 {
                return false;
            }
            run += 1;
        } else {
            run = 0;
        }
        k += 1;
    }
    true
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
        r matches Err(e) ==> !(e is NestedRepetition),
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
        let Some(close) = find_char(chars, i + 3, '}') else {
            return Err(Refusal::MissingBrace);
        };
        push_chars(out, chars, i, close + 1);
        proof! {
            lemma_piece(Some(d), chars@, i as int, close + 1, before, chars@.subrange(i as int, close + 1));
        }
        return Ok(close + 1);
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
        r matches Err(e) ==> !(e is NestedRepetition),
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
            let from = if chars[i + 2] == '^' { i + 3 } else { i + 2 };
            if d.refuse && !is_posix_class(chars, from, end) {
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
///
/// Proved: a name is refused as a duplicate only when a group took it, and `names` never holds
/// one name twice.
#[verus_spec(r =>
    requires
        d.refuse,
        i + 1 < chars@.len(),
        chars@[i as int] == '(',
        chars@[i + 1] == '?',
        *old(depth) <= MAX_DEPTH,
        names_within(old(names)@, chars@.len() as int),
        names_once(chars@, old(names)@),
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i < j && done(Some(d), chars@, j as int, final(out)@),
        r matches Err(e) ==> !(e is NestedRepetition),
        *final(depth) <= MAX_DEPTH,
        names_within(final(names)@, chars@.len() as int),
        r is Ok ==> names_once(chars@, final(names)@),
        r matches Err(Refusal::DuplicateGroupName(from, to)) ==> from <= to <= chars@.len()
            && name_taken(chars@, old(names)@, from as int, to as int),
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
        proof! { lemma_name_pushed(chars@, names@, start, close); }
        names.push((start, close));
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
    if j < len && (chars[j] == ':' || chars[j] == ')') && chars[i + 2] != 'P' {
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
        r matches Err(e) ==> !(e is NestedRepetition),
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
/// a dialect that refuses) written as it is, or a literal `{` written `\{`. The index after what
/// it read, and whether it was a repetition.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '{',
        done(Some(d), chars@, i as int, old(out)@),
    ensures
        r matches Ok(next) ==> i < next.0 && done(Some(d), chars@, next.0 as int, final(out)@),
        r matches Err(e) ==> !(e is NestedRepetition),
)]
fn counted(
    chars: &[char],
    i: usize,
    repeated: bool,
    d: Dialect,
    out: &mut String,
) -> Result<(usize, bool), Refusal> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    // A refusing dialect reads `{` as RE2 does: a count only when RE2 parses its numbers.
    let found = repetition_at(chars, i);
    let counts = match found {
        Some((end, _, _)) => !d.refuse || re2_counts(chars, i, end),
        None => false,
    };
    let found = if counts { found } else { None };
    let Some((end, low, high)) = found else {
        out.push('\\');
        out.push('{');
        proof! {
            assert(out@ =~= before + seq!['\\', chars@[i as int]]);
            lemma_piece(Some(d), chars@, i as int, i + 1, before, seq!['\\', chars@[i as int]]);
        }
        return Ok((i + 1, false));
    };
    if d.refuse {
        if repeated {
            return Err(Refusal::BadRepetition('{'));
        }
        let too_high = match high {
            Some(h) => h > MAX_REPEAT,
            None => false,
        };
        if low > MAX_REPEAT || too_high {
            return Err(Refusal::RepetitionTooLarge);
        }
    }
    push_chars(out, chars, i, end);
    proof! {
        lemma_piece(Some(d), chars@, i as int, end as int, before, chars@.subrange(i as int, end as int));
    }
    let mut i = end;
    if d.refuse && i < len && chars[i] == '?' {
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
        r matches Err(e) ==> !(e is NestedRepetition),
)]
pub fn rewrite(chars: &[char], d: Dialect, out: &mut String) -> Result<(), Refusal> {
    let len = chars.len();
    let mut i = 0;
    // Inside a character class (a dialect without `class_machine` only tracks `[` and `]`).
    let mut in_class = false;
    // The last item was a repetition operator (`*`, `+`, `?`, `{n,m}`).
    let mut repeated = false;
    let mut depth = 0u32;
    let mut names: Vec<(usize, usize)> = Vec::new();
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
            names_once(chars@, names@),
            gone ==> no_posix_end_from(chars@, i as int + 2),
        decreases len - i,
    ))]
    while i < len {
        let c = chars[i];
        if c == '\\' {
            i = escape(chars, i, in_class, d, out)?;
            repeated = false;
        } else if d.class_machine && in_class {
            let (next, closes) = class_item(chars, i, d, &mut gone, out)?;
            i = next;
            in_class = !closes;
        } else if c == '[' {
            in_class = true;
            i = open_class(chars, i, d, out);
            repeated = false;
        } else if !d.class_machine && c == ']' {
            // A dialect that reads no classes: any `]` ends the class it thinks it is in.
            in_class = false;
            i = plain(chars, i, d, out);
        } else if d.refuse && (c == '*' || c == '+' || c == '?') {
            i = operator(chars, i, d, repeated, out)?;
            repeated = true;
        } else if d.refuse && c == '(' && i + 1 < len && chars[i + 1] == '?' {
            i = group(chars, i, d, &mut names, &mut depth, out)?;
            repeated = false;
        } else if c == '{' && !in_class {
            let (next, found) = counted(chars, i, repeated, d, out)?;
            i = next;
            repeated = found && d.refuse;
        } else {
            if d.refuse {
                if c == '(' {
                    if depth >= MAX_DEPTH {
                        return Err(Refusal::TooDeep);
                    }
                    depth += 1;
                } else if c == ')' {
                    depth = if depth > 0 { depth - 1 } else { 0 };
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

/// A host that knows every script: [`nested_counts`] asks [`read`] about counts only.
#[verus_verify]
struct AnyScript;

#[verus_verify]
impl Scripts for AnyScript {
    fn known(&mut self, _chars: &[char], _from: usize, _to: usize) -> bool {
        true
    }
}

/// Where `chars` nests counted repetitions whose counts multiply past [`MAX_REPEAT`]
/// (`(a{500}){3}`), which RE2 refuses: the span of the count that goes over, or `None`.
///
/// The check is [`read`]'s, whose acceptance Verus proves `products_ok` (#4121): a pattern it
/// takes nests no product over the bound, so such a product is always its refusal. It reports
/// only that fault: a count over the bound alone or a range that descends (`a{3,2}`), which
/// [`read`] refuses the same way, is not a product, and a pattern [`read`] refuses for another
/// reason first is not looked at further (the caller's parser answers for it).
#[verus_spec(r =>
    ensures
        r matches Some(span) ==> span.0 < span.1 <= chars@.len() && chars@[span.0 as int] == '{',
)]
pub fn nested_counts(chars: &[char]) -> Option<(usize, usize)> {
    let mut scratch = String::new();
    let Err(Fault::RepetitionSize(from, to)) = read(chars, &mut AnyScript, &mut scratch) else {
        return None;
    };
    if !(from < to && to <= chars.len() && chars[from] == '{') {
        return None;
    }
    let (_, low, high) = repetition_at(chars, from)?;
    let alone = match high {
        Some(h) => h > MAX_REPEAT || h < low,
        None => false,
    };
    if low > MAX_REPEAT || alone {
        return None;
    }
    Some((from, to))
}

/// Whether `chars` counts a group with a `{` inside: a `{` before a `){`. A product of counts
/// needs a counted repetition of a group that holds another, so a pattern without one has none,
/// and [`check`] skips [`nested_counts`]' second read of it (and that read's allocations): most
/// patterns hold no count at all.
#[verus_spec(r => ensures r == counts_group(chars@))]
fn counts_a_group(chars: &[char]) -> bool {
    let mut seen = false;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= chars@.len(),
            seen == exists|i: int| 0 <= i < k && #[trigger] chars@[i] == '{',
            forall|i: int, j: int| 0 <= i < j < k ==> !group_counted_at(chars@, i, j),
        decreases chars@.len() - k,
    ))]
    while k < chars.len() {
        if seen && chars[k] == ')' && k + 1 < chars.len() && chars[k + 1] == '{' {
            proof! {
                let i = choose|i: int| 0 <= i < k && #[trigger] chars@[i] == '{';
                assert(group_counted_at(chars@, i, k as int));
            }
            return true;
        }
        if chars[k] == '{' {
            seen = true;
        }
        k += 1;
    }
    false
}

/// [`rewrite`], and for a dialect that refuses, RE2's bound on nested counts
/// ([`nested_counts`]): `(a{500}){3}` is [`Refusal::NestedRepetition`].
///
/// Proved: only a dialect that refuses gives that refusal, only for a pattern with a counted group
/// that holds a `{` (`counts_group`), and its span starts at a `{` of the pattern.
#[verus_spec(r =>
    requires
        old(out)@.len() == 0,
    ensures
        r is Ok ==> rewrites(Some(d), chars@, final(out)@),
        r matches Err(Refusal::NestedRepetition(from, to)) ==> d.refuse && counts_group(chars@)
            && from < to <= chars@.len() && chars@[from as int] == '{',
)]
pub fn check(chars: &[char], d: Dialect, out: &mut String) -> Result<(), Refusal> {
    rewrite(chars, d, out)?;
    let product = if d.refuse && counts_a_group(chars) {
        nested_counts(chars)
    } else {
        None
    };
    match product {
        Some((from, to)) => Err(Refusal::NestedRepetition(from, to)),
        None => Ok(()),
    }
}

verus! {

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

/// The name a group took: the text of its span.
pub open spec fn name_at(chars: Seq<char>, name: (usize, usize)) -> Seq<char> {
    chars.subrange(name.0 as int, name.1 as int)
}

/// Whether one of `names` is the text `chars[from..to]`.
pub open spec fn name_taken(
    chars: Seq<char>,
    names: Seq<(usize, usize)>,
    from: int,
    to: int,
) -> bool {
    exists|n: int|
        0 <= n < names.len() && #[trigger] name_at(chars, names[n]) == chars.subrange(from, to)
}

/// No two groups took the same name.
pub open spec fn names_once(chars: Seq<char>, names: Seq<(usize, usize)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < names.len() ==> #[trigger] name_at(chars, names[a]) != #[trigger] name_at(
            chars,
            names[b],
        )
}

/// A name no group took, added: the names stay inside the pattern and distinct.
proof fn lemma_name_pushed(chars: Seq<char>, names: Seq<(usize, usize)>, from: usize, to: usize)
    requires
        from <= to <= chars.len(),
        names_within(names, chars.len() as int),
        names_once(chars, names),
        !name_taken(chars, names, from as int, to as int),
    ensures
        names_within(names.push((from, to)), chars.len() as int),
        names_once(chars, names.push((from, to))),
{
}

/// A `{` at `i` before a `){` at `j`.
pub open spec fn group_counted_at(chars: Seq<char>, i: int, j: int) -> bool {
    0 <= i < j && j + 1 < chars.len() && chars[i] == '{' && chars[j] == ')' && chars[j + 1] == '{'
}

/// Whether `chars` holds a `{` before a `){`.
pub open spec fn counts_group(chars: Seq<char>) -> bool {
    exists|i: int, j: int| #[trigger] group_counted_at(chars, i, j)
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
mod tests {
    use super::*;

    /// RE2's ASCII classes by name, and nothing else.
    #[test]
    fn a_posix_class_is_one_of_re2_s_names() {
        let chars: Vec<char> = "[:alpha:][:alphas:][:Alpha:]".chars().collect();
        assert!(is_posix_class(&chars, 2, 7));
        assert!(!is_posix_class(&chars, 11, 17));
        assert!(!is_posix_class(&chars, 21, 26));
        assert!(!is_posix_class(&chars, 2, 2));
        assert!(!is_posix_class(&chars, 26, 40));
    }

    fn checked(pattern: &str, d: Dialect) -> Result<String, Refusal> {
        let chars: Vec<char> = pattern.chars().collect();
        let mut out = String::new();
        check(&chars, d, &mut out).map(|()| out)
    }

    /// YARA-L reads RE2's braced escapes whole and refuses what RE2 refuses (#4148). Each case
    /// is google-re2's answer.
    #[test]
    fn yaral_reads_braced_escapes_and_refuses_as_re2() {
        for (pattern, out) in [
            (r"\p{L}", r"\p{L}"),
            (r"\P{Greek}", r"\P{Greek}"),
            (r"\x{263a}", r"\x{263a}"),
            ("[]a]", r"[\]a]"),
            ("[a**]", "[a**]"),
        ] {
            assert_eq!(
                checked(pattern, Dialect::YARAL).as_deref(),
                Ok(out),
                "{pattern}"
            );
        }
        assert_eq!(
            checked("a**", Dialect::YARAL),
            Err(Refusal::BadRepetition('*'))
        );
        assert_eq!(
            checked("a{1001}", Dialect::YARAL),
            Err(Refusal::RepetitionTooLarge)
        );
        assert_eq!(
            checked("(a{500}){3}", Dialect::YARAL),
            Err(Refusal::NestedRepetition(8, 11))
        );
        assert_eq!(
            checked(r"\x{263a", Dialect::YARAL),
            Err(Refusal::MissingBrace)
        );
    }

    /// RE2's `ParseInteger` takes no leading zero and at most nine digits: past that, `{` is a
    /// literal, not a count, so a refusing dialect neither bounds nor refuses it (#4148).
    #[test]
    fn counts_re2_cannot_read_are_literal_braces() {
        for d in [Dialect::YARAL, Dialect::EXABEAM] {
            for (pattern, out) in [
                ("a{01001}", r"a\{01001}"),
                ("a{1234567890}", r"a\{1234567890}"),
                ("a*{01}", r"a*\{01}"),
                ("a{2}{01}", r"a{2}\{01}"),
                ("a{1,0999}", r"a\{1,0999}"),
                ("a{10,01}", r"a\{10,01}"),
            ] {
                // YARA-L writes a literal `}` as `\x{7D}`, Exabeam as itself.
                let got = checked(pattern, d).map(|o| o.replace(r"\x{7D}", "}"));
                assert_eq!(got.as_deref(), Ok(out), "{pattern}");
            }
            // Still counts: a lone zero, and nine digits.
            assert_eq!(checked("a{0}", d).as_deref(), Ok("a{0}"));
            assert_eq!(checked("a{123456789}", d), Err(Refusal::RepetitionTooLarge));
            assert_eq!(checked("a*{0}", d), Err(Refusal::BadRepetition('{')));
        }
    }

    /// Exabeam refuses a product of nested counts over 1000, as RE2 does, and keeps what RE2
    /// takes (#4148). Each case is google-re2's answer.
    #[test]
    fn exabeam_refuses_nested_counts_past_the_bound() {
        for (pattern, span) in [
            ("(a{500}){3}", (8, 11)),
            ("(a{2}){501}", (6, 11)),
            ("(a{500,}){3}", (9, 12)),
            ("((a{10}){10}){11}", (13, 17)),
            ("x(a{500}){3}?y", (9, 13)),
        ] {
            assert_eq!(
                checked(pattern, Dialect::EXABEAM),
                Err(Refusal::NestedRepetition(span.0, span.1)),
                "{pattern}"
            );
        }
        for pattern in [
            "(a{10}){3}",
            "a{1000}",
            "(a{2}){500}",
            "(a{500}){2,}",
            "(a{1000}){0}",
            "((a{10}){10}){10}",
            "(a{500})(b{3})",
            "[(a{500}){3}]",
        ] {
            assert!(checked(pattern, Dialect::EXABEAM).is_ok(), "{pattern}");
        }
        assert_eq!(
            checked("a{1001}", Dialect::EXABEAM),
            Err(Refusal::RepetitionTooLarge)
        );
    }

    /// A product of counts needs a counted group that holds a count: `check` reads only such a
    /// pattern a second time.
    #[test]
    fn counts_a_group_needs_a_count_inside_a_counted_group() {
        for (pattern, found) in [
            ("", false),
            ("a{3}", false),
            ("a{2}b{3}", false),
            ("(a){3}", false),
            (r"\x{41}(a){3}", true),
            ("(a{2}){3}", true),
            ("((a{2})b){3}", true),
            ("(a{2})", false),
        ] {
            let chars: Vec<char> = pattern.chars().collect();
            assert_eq!(counts_a_group(&chars), found, "{pattern}");
        }
    }

    fn strict(pattern: &str) -> Result<String, Fault> {
        let chars: Vec<char> = pattern.chars().collect();
        let mut out = String::new();
        read(&chars, &mut AnyScript, &mut out).map(|()| out)
    }

    fn chars(text: &str) -> Vec<char> {
        text.chars().collect()
    }

    /// A group's name is taken once: the second group of that name is refused at its name, and a
    /// name that only starts or ends like another, or is as long, is another name.
    #[test]
    fn a_group_name_is_taken_once() {
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            assert_eq!(
                checked("(?P<n>a)(?P<nn>b)(?P<m>c)(?<mn>d)", d).as_deref(),
                Ok("(?P<n_n>a)(?P<n_nn>b)(?P<n_m>c)(?P<n_mn>d)")
            );
            assert_eq!(
                checked("(?P<nm>a)(?P<n>b)(?<nm>c)", d),
                Err(Refusal::DuplicateGroupName(20, 22))
            );
        }
    }

    /// RE2's flags are `i`, `m`, `s` and `U` (and `-` before the ones turned off): each passes,
    /// and the first other letter is the refusal.
    #[test]
    fn re2_flags_pass_and_the_first_other_letter_is_refused() {
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            for pattern in [
                "(?i)a", "(?m)a", "(?s)a", "(?U)a", "(?i-s)a", "(?im:a)", "(?)a",
            ] {
                assert_eq!(checked(pattern, d).as_deref(), Ok(pattern), "{pattern}");
            }
            assert_eq!(checked("(?x)a", d), Err(Refusal::Flag('x')));
            assert_eq!(checked("(?ix:a)", d), Err(Refusal::Flag('x')));
            assert_eq!(checked("(?>a)", d), Err(Refusal::AtomicGroup));
        }
        // Flags are checked only in a group seen to close (`:` or `)`) that is no `(?P`: the
        // rest is left to the host's parser.
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            assert_eq!(checked("(?i", d).as_deref(), Ok("(?i"));
            assert_eq!(checked("(?x", d).as_deref(), Ok("(?x"));
            assert_eq!(checked("(?x>a)", d).as_deref(), Ok("(?x>a)"));
            assert_eq!(checked("a(?P)", d).as_deref(), Ok("a(?P)"));
        }
        assert_eq!(bad_flag(&chars("imsU-"), 0, 5), None);
        assert_eq!(bad_flag(&chars("imsU-x"), 0, 6), Some('x'));
        assert_eq!(bad_flag(&chars("xi"), 1, 2), None);
    }

    /// A group's name, as this module reads it: ASCII letters, digits and `_`, at least one (the
    /// strict reader takes any alphanumeric character).
    #[test]
    fn group_names_take_letters_digits_and_underscores() {
        assert!(is_group_name(&chars("a_1Z"), 0, 4));
        assert!(is_group_name(&chars("_"), 0, 1));
        assert!(!is_group_name(&chars("a-b"), 0, 3));
        assert!(!is_group_name(&chars("ab"), 1, 1));
        assert_eq!(
            checked("(?P<a_1>x)", Dialect::EXABEAM).as_deref(),
            Ok("(?P<n_a_1>x)")
        );
        assert_eq!(
            checked("(?<_b>x)", Dialect::YARAL).as_deref(),
            Ok("(?P<n__b>x)")
        );
        assert_eq!(strict("(?P<a_é>x)").as_deref(), Ok("(x)"));
        assert_eq!(strict("(?<n_1>x)").as_deref(), Ok("(x)"));
        assert_eq!(strict("(?<n-1>x)"), Err(Fault::NamedGroup(0, 7)));
    }

    /// The digits at a position: where they end and their value, `u32::MAX` once it overflows.
    #[test]
    fn digits_read_their_value_up_to_u32_max() {
        assert_eq!(digits(&chars("x"), 0), (0, None));
        assert_eq!(digits(&chars("a12b"), 1), (3, Some(12)));
        assert_eq!(digits(&chars("4294967290"), 0), (10, Some(4_294_967_290)));
        assert_eq!(digits(&chars("4294967295"), 0), (10, Some(u32::MAX)));
        assert_eq!(digits(&chars("4294967296"), 0), (10, Some(u32::MAX)));
        assert_eq!(digits(&chars("42949672950"), 0), (11, Some(u32::MAX)));
        assert_eq!(digits(&chars("429496730"), 0), (9, Some(429_496_730)));
        assert_eq!(digits(&chars("4294967300"), 0), (10, Some(u32::MAX)));
    }

    /// `{n}`, `{n,}` and `{n,m}`: the index after `}` and the counts; anything else is no
    /// repetition.
    #[test]
    fn repetitions_read_their_counts() {
        assert_eq!(repetition_at(&chars("a{2}"), 1), Some((4, 2, Some(2))));
        assert_eq!(repetition_at(&chars("a{2,}b"), 1), Some((5, 2, None)));
        assert_eq!(repetition_at(&chars("a{2,3}"), 1), Some((6, 2, Some(3))));
        assert_eq!(repetition_at(&chars("a{2;3}"), 1), None);
        assert_eq!(repetition_at(&chars("a{2,3"), 1), None);
        assert_eq!(repetition_at(&chars("a{,3}"), 1), None);
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            for pattern in ["a{2}", "a{2,}", "a{2,3}", "a{1,1000}", "a{2}?"] {
                assert_eq!(checked(pattern, d).as_deref(), Ok(pattern), "{pattern}");
            }
            assert_eq!(checked("a{1,1001}", d), Err(Refusal::RepetitionTooLarge));
            assert_eq!(checked("a{1001,}", d), Err(Refusal::RepetitionTooLarge));
        }
    }

    /// RE2's octal escapes: `\0`, and `\1`-`\7` before another octal digit, are code points;
    /// any other digit is a back-reference.
    #[test]
    fn octal_escapes_are_code_points_and_other_digits_back_references() {
        assert_eq!(checked(r"\0", Dialect::EXABEAM).as_deref(), Ok(r"\x{0}"));
        assert_eq!(checked(r"\12", Dialect::EXABEAM).as_deref(), Ok(r"\x{A}"));
        assert_eq!(checked(r"\12", Dialect::YARAL).as_deref(), Ok(r"\x{a}"));
        assert_eq!(checked(r"\101", Dialect::YARAL).as_deref(), Ok(r"\x{41}"));
        assert_eq!(checked(r"\1", Dialect::YARAL), Err(Refusal::BackReference));
        assert_eq!(checked(r"\18", Dialect::YARAL), Err(Refusal::BackReference));
    }

    /// `\Q..\E` quotes up to the first `\E`, and what follows is read as a pattern again; without
    /// an `\E` the quote runs to the end.
    #[test]
    fn a_quote_ends_at_its_backslash_e() {
        for (pattern, yaral, exabeam) in [
            (r"\Qa.b\Ec+", r"a\.bc+", r"\x{61}\x{2E}\x{62}c+"),
            (r"x\Q.\E.\Q+\E", r"x\..\+", r"x\x{2E}.\x{2B}"),
            (r"\Q\d\E\d", r"\\d\d", r"\x{5C}\x{64}\d"),
            (r"\Q.E", r"\.E", r"\x{2E}\x{45}"),
            (r"\Q.\", r"\.\\", r"\x{2E}\x{5C}"),
        ] {
            assert_eq!(
                checked(pattern, Dialect::YARAL).as_deref(),
                Ok(yaral),
                "{pattern}"
            );
            assert_eq!(
                checked(pattern, Dialect::EXABEAM).as_deref(),
                Ok(exabeam),
                "{pattern}"
            );
        }
    }

    /// RE2 has no look-around, ahead or behind, positive or negative. `(?<a` and `(?P<a` open a
    /// named group.
    #[test]
    fn every_look_around_is_refused_as_one() {
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            for pattern in [
                "(?=a)",
                r"^(?!.*\.exe$)",
                "(?<=cmd )/c",
                r"(?<!\\)powershell",
            ] {
                assert_eq!(checked(pattern, d), Err(Refusal::LookAround), "{pattern}");
            }
            for pattern in ["(?<a>x)", "(?P<a>x)"] {
                assert_eq!(
                    checked(pattern, d).as_deref(),
                    Ok("(?P<n_a>x)"),
                    "{pattern}"
                );
            }
        }
    }

    /// Exabeam reads RE2's braced escapes whole, as YARA-L does.
    #[test]
    fn exabeam_reads_braced_escapes_whole() {
        for pattern in [r"\p{Greek}", r"\P{L}", r"\x{263a}"] {
            assert_eq!(
                checked(pattern, Dialect::EXABEAM).as_deref(),
                Ok(pattern),
                "{pattern}"
            );
        }
        assert_eq!(
            checked(r"\p{L", Dialect::EXABEAM),
            Err(Refusal::MissingBrace)
        );
    }

    /// Inside a class: `[:name:]` is one of RE2's POSIX classes (or its negation, `[:^name:]`),
    /// a lower-case name RE2 lacks is refused, and `[]` starts with a literal `]`.
    #[test]
    fn posix_classes_inside_a_class() {
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            for pattern in ["[[:alpha:]]", "[[:^digit:]x]", "[^[:space:]]"] {
                assert_eq!(checked(pattern, d).as_deref(), Ok(pattern), "{pattern}");
            }
            assert_eq!(checked("[[:foo:]]", d), Err(Refusal::PosixClass(3, 6)));
            assert_eq!(checked("[[:^foo:]]", d), Err(Refusal::PosixClass(4, 7)));
            // RE2 refuses every name it lacks, whatever its letters (#4285).
            for (pattern, from, to) in [
                ("[[:FOO:]]", 3, 6),
                ("[[:Alpha:]]", 3, 8),
                ("[[:a1:]]", 3, 5),
                ("[[::]]", 3, 3),
                ("[[:a b:]]", 3, 6),
                ("[[:^:]]", 4, 4),
                ("x[[:Foo:]]y", 4, 7),
                ("[[:\u{e9}:]]", 3, 4),
                ("[[:a]x:]]", 3, 6),
            ] {
                assert_eq!(
                    checked(pattern, d),
                    Err(Refusal::PosixClass(from, to)),
                    "{pattern}"
                );
            }
            for pattern in ["[[:foo]", "[a[:digit:]b]", "[[:word:]]", "[[:^ascii:]]"] {
                assert!(checked(pattern, d).is_ok(), "{pattern}");
            }
        }
        assert_eq!(checked("[]a]", Dialect::EXABEAM).as_deref(), Ok(r"[\]a]"));
        assert_eq!(checked("[^]a]", Dialect::EXABEAM).as_deref(), Ok(r"[^\]a]"));
        assert_eq!(
            checked("[[a]", Dialect::EXABEAM).as_deref(),
            Ok(r"[\x{5B}a]")
        );
        assert_eq!(strict("[[:^alpha:]]").as_deref(), Ok("[[:^alpha:]]"));
        assert_eq!(strict("[[:^foo:]]"), Err(Fault::BadClassName(3, 7)));
        assert_eq!(strict("[[:FOO:]]"), Err(Fault::BadClassName(3, 6)));
    }

    /// A repetition operator after another is refused, `?` among them; `(` and `)` count the
    /// depth, which only an open group adds to.
    #[test]
    fn repeated_operators_and_depth() {
        for d in [Dialect::EXABEAM, Dialect::YARAL] {
            assert_eq!(checked("a?*", d), Err(Refusal::BadRepetition('*')));
            assert_eq!(checked("a+?", d).as_deref(), Ok("a+?"));
            assert_eq!(checked("a*+", d), Err(Refusal::PossessiveQuantifier));
            let siblings = "()".repeat(1001);
            assert_eq!(checked(&siblings, d).as_deref(), Ok(siblings.as_str()));
            let mut nested = "(".repeat(1000);
            nested.push_str(&")".repeat(1000));
            assert!(checked(&nested, d).is_ok());
            assert_eq!(checked(&"(".repeat(1001), d), Err(Refusal::TooDeep));
            // A group with flags (`(?i:`) is a group too; flags alone (`(?i)`) are not.
            assert_eq!(checked(&"(?:".repeat(1001), d), Err(Refusal::TooDeep));
            assert_eq!(checked(&"(?i:".repeat(1001), d), Err(Refusal::TooDeep));
            let flags = "(?i)".repeat(1001);
            assert_eq!(checked(&flags, d).as_deref(), Ok(flags.as_str()));
        }
    }

    /// A dialect that reads no classes still reads repetitions outside one: only `]` ends the
    /// class it thinks it is in.
    #[test]
    fn a_dialect_without_classes_reads_operators() {
        let d = Dialect {
            class_machine: false,
            ..Dialect::YARAL
        };
        assert_eq!(checked("a**", d), Err(Refusal::BadRepetition('*')));
        assert_eq!(checked("[a]**", d), Err(Refusal::BadRepetition('*')));
        assert_eq!(checked("[a]b*", d).as_deref(), Ok("[a]b*"));
        // After a `]` the reader is out of the class: a count is a count again.
        assert_eq!(checked("[a]{2}{3}", d), Err(Refusal::BadRepetition('{')));
    }

    /// The strict reader's flags: `i`, `m`, `s` and `U` on and off, set aside until the next
    /// literal, or a group of their own; a look-around is refused whole.
    #[test]
    fn strict_flags_and_look_arounds() {
        assert_eq!(strict("(?m:a)").as_deref(), Ok("(?m:a)"));
        assert_eq!(strict("(?s:a)").as_deref(), Ok("(?s:a)"));
        assert_eq!(strict("(?i)a").as_deref(), Ok("(?i)a"));
        assert_eq!(strict("(?-i)a").as_deref(), Ok("(?-i)a"));
        assert_eq!(strict("(?=a)"), Err(Fault::LookAround(2, 4)));
        assert_eq!(strict("(?!a)"), Err(Fault::LookAround(2, 4)));
        assert_eq!(strict("(?<=a)b"), Err(Fault::LookAround(2, 4)));
        assert_eq!(strict("(?<!a)b"), Err(Fault::LookAround(2, 4)));
    }

    /// The strict reader's class escapes pass as written, in a class too; its assertions pass
    /// outside a class only.
    #[test]
    fn strict_class_escapes_and_assertions() {
        for c in ['d', 'D', 's', 'S', 'w', 'W'] {
            for pattern in [format!(r"a\{c}+"), format!(r"[a\{c}]")] {
                assert_eq!(strict(&pattern).as_ref(), Ok(&pattern), "{pattern}");
            }
        }
        for c in ['A', 'z', 'b', 'B'] {
            let pattern = format!(r"\{c}a");
            assert_eq!(strict(&pattern).as_ref(), Ok(&pattern), "{pattern}");
            let class = format!(r"[\{c}]");
            assert_eq!(strict(&class), Err(Fault::BadEscape(c)), "{class}");
        }
        assert_eq!(strict(r"a\Z"), Err(Fault::BadEscape('Z')));
    }

    /// A repetition with nothing before it is refused at the operator's span, with the lazy `?`
    /// after it as in RE2's own message.
    #[test]
    fn a_strict_repetition_needs_an_operand() {
        assert_eq!(strict("*a"), Err(Fault::NoArgument(0, 1)));
        assert_eq!(strict("cmd|+x"), Err(Fault::NoArgument(4, 5)));
        assert_eq!(strict("ab(*?c)"), Err(Fault::NoArgument(3, 5)));
        assert_eq!(strict("a|{2}?"), Err(Fault::NoArgument(2, 6)));
    }

    /// `\p` names a property, `\P` and `^` negate it (twice is not negated), braced or not.
    #[test]
    fn strict_properties_and_their_negations() {
        assert_eq!(strict(r"\p{L}").as_deref(), Ok(r"\p{L}"));
        assert_eq!(strict(r"\P{L}").as_deref(), Ok(r"\P{L}"));
        assert_eq!(strict(r"\pL").as_deref(), Ok(r"\p{L}"));
        assert_eq!(strict(r"\PL").as_deref(), Ok(r"\P{L}"));
        assert_eq!(strict(r"\p{^L}").as_deref(), Ok(r"\P{L}"));
        assert_eq!(strict(r"\P{^L}").as_deref(), Ok(r"\p{L}"));
        assert_eq!(strict(r"\p{^Greek}").as_deref(), Ok(r"\P{Greek}"));
    }

    /// `nested_counts` reports products only: a lone count over the bound and a descending
    /// range are the same fault of `read`, and not its to report.
    #[test]
    fn nested_counts_reports_products_only() {
        let at = |p: &str| nested_counts(&p.chars().collect::<Vec<_>>());
        assert_eq!(at("(a{500}){3}"), Some((8, 11)));
        assert_eq!(at("a{1001}"), None);
        assert_eq!(at("a{3,2}"), None);
        assert_eq!(at("(a{2}){3,2}"), None);
        assert_eq!(at("(a{10}){3}"), None);
        // A pattern `read` refuses earlier for another reason is not looked at further.
        assert_eq!(at(r"\8(a{500}){3}"), None);
    }

    fn known(name: &str) -> bool {
        property(&name.chars().collect::<Vec<_>>())
    }

    #[test]
    fn a_property_is_any_a_category_or_a_script_of_re2() {
        // `Any`; a one-letter and a two-letter category; a script; each with `^`.
        for name in [
            "Any",
            "L",
            "N",
            "Lu",
            "Nd",
            "Zs",
            "Greek",
            "Latin",
            "Old_Italic",
            "Tai_Tham",
            "Nko",
            "SignWriting",
            "Nag_Mundari",
            "^Greek",
            "^L",
            "^Lu",
            "^Any",
        ] {
            assert!(known(name), "{name}");
        }
        // Empty, `^` alone, a doubled `^`, names RE2 lacks (ISO aliases, names `regex-syntax`
        // normalises, a newer script) and other spellings of names it has.
        for name in [
            "",
            "^",
            "^^L",
            "Letter",
            "Alphabetic",
            "sc=Greek",
            "greek",
            "GREEK",
            "any",
            "l",
            "LL",
            "Latn",
            "Hani",
            "Olditalic",
            "Taitham",
            "N_Ko",
            "Qaac",
            "latin",
            "Garay",
            "Todhri",
            "Unknown",
            "Katakana_Or_Hiragana",
            "Signwriting",
            "^Latn",
            "X",
            "Greek ",
            " L",
        ] {
            assert!(!known(name), "{name:?}");
        }
    }

    /// The table is google-re2's 163 names, sorted and unique for the binary search, and each
    /// is taken (the shape `strict::known_property` asks of a script holds for all).
    #[test]
    fn the_script_table_is_re2s() {
        assert_eq!(RE2_SCRIPTS.len(), 163);
        assert!(RE2_SCRIPTS.windows(2).all(|pair| pair[0] < pair[1]));
        for name in RE2_SCRIPTS {
            assert!(known(name), "{name}");
        }
    }

    fn unknown(pattern: &str) -> Option<String> {
        let chars: Vec<char> = pattern.chars().collect();
        unknown_property(&chars).map(|(from, to)| chars[from..to].iter().collect())
    }

    #[test]
    fn the_first_unknown_property_is_found_as_written() {
        for (pattern, found) in [
            (r"\p{Letter}", r"\p{Letter}"),
            (r"\P{Letter}", r"\P{Letter}"),
            (r"a\p{Letter}b", r"\p{Letter}"),
            (r"[\p{Letter}]", r"\p{Letter}"),
            (r"\pL\p{Latin}\p{sc=Greek}\p{Letter}", r"\p{sc=Greek}"),
            (r"\p{^Letter}", r"\p{^Letter}"),
            (r"\Pp", r"\Pp"),
            (r"\\\p{Letter}", r"\p{Letter}"),
            (r"\Q\E\p{Letter}", r"\p{Letter}"),
            (r"abc\Q\E\p{Letter}", r"\p{Letter}"),
            // No brace: the name is the one character after `\p`, of any width.
            (r"\p^", r"\p^"),
            (r"\p^L", r"\p^"),
            (r"\pé", r"\pé"),
            (r"\p{é}", r"\p{é}"),
            (r"é\pé", r"\pé"),
            // RE2: `\Q\\E` is a quote closed by the `\E`, so `\p{Letter}` after it is read.
            (r"\Q\\E\p{Letter}", r"\p{Letter}"),
            // RE2: a `\E` that closes no `\Q` is its own error; the scanner reads past it.
            (r"\E\p{Letter}", r"\p{Letter}"),
        ] {
            assert_eq!(unknown(pattern).as_deref(), Some(found), "{pattern}");
        }
        for pattern in [
            "",
            r"\p{L}",
            r"\pL",
            r"\p{Greek}",
            r"\P{^Greek}",
            r"[\p{^Greek}]",
            r"\p{Any}",
            r"\\p{Letter}",
            r"\Q\p{Letter}\E",
            r"\Q\p{Letter}",
            r"\Q\p{Letter}\E",
            r"\Q\\\p{Letter}\E",
            r"\Q\\E\p{Greek}",
            r"\E\p{Greek}",
            r"\p{Letter",
            r"\p",
            r"\P",
            r"\",
            r"\d",
            r"\Q",
            r"\p{Greek}\d",
            r"ab\p",
            "p{Letter}",
            r"\x{Letter}",
        ] {
            assert_eq!(unknown(pattern), None, "{pattern}");
        }
    }

    #[test]
    fn a_negation_inside_the_braces_is_flipped() {
        for (rust, flipped) in [
            (r"\p{^Greek}", r"\P{Greek}"),
            (r"\P{^Greek}", r"\p{Greek}"),
            (r"a[\p{^L}]b\P{^N}", r"a[\P{L}]b\p{N}"),
            (r"\p{Greek}", r"\p{Greek}"),
            (r"\\p{^Greek}", r"\\p{^Greek}"),
            (r"\Q\p{^Greek}\E", r"\Q\p{^Greek}\E"),
            (r"\Q\p{^Greek}", r"\Q\p{^Greek}"),
            (r"\Q\\E\p{^Greek}", r"\Q\\E\P{Greek}"),
            (r"\p{L", r"\p{L"),
            (r"\", r"\"),
            ("é\\p{^L}", "é\\P{L}"),
        ] {
            assert_eq!(negations_flipped(rust), flipped, "{rust}");
        }
    }

    /// A pattern with no `{^` is handed back, not copied: the checks read every pattern.
    #[test]
    fn a_pattern_with_no_negation_is_not_copied() {
        for rust in [r"\p{Greek}", r"a+b", "", r"\P{L}{^", r"{^"] {
            let out = negations_flipped(rust);
            assert_eq!(
                matches!(out, std::borrow::Cow::Borrowed(_)),
                !rust.contains("{^"),
                "{rust}"
            );
            assert_eq!(out, rust, "{rust}");
        }
        assert!(matches!(
            negations_flipped(r"\p{^Greek}"),
            std::borrow::Cow::Owned(ref s) if s == r"\P{Greek}"
        ));
    }
}
