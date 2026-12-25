//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, "Raw record paths" and Verification V7.
//!
//! A JSON-path leaf's `path`, read into one of three classes so that no path a JSONPath
//! dialect could take is refused, and split into tokens for a highlighter. [`read_path`]
//! returns exactly the class `class` defines.

#![expect(
    clippy::many_single_char_names,
    reason = "bytes and places, named alike in the code and its specification"
)]
#![expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::token::tiled;
use crate::token::{Class, Token, mark, push};

/// What a token of a path is.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathKind {
    /// `$`.
    Root,
    /// A member name.
    Name,
    /// A quoted name, inside brackets.
    Quoted,
    /// Digits.
    Index,
    /// `[` or `]`.
    Bracket,
    /// `.` (a `..` is two).
    Delimiter,
    /// `*`, `?`, `@`, `:`, `,` and every other character of a filter or an odd path.
    Operator,
    /// The token at the broken place.
    Error,
}

impl PathKind {
    /// The `HighlightSpec` capture (`highlights/spec.toml`).
    #[must_use]
    pub fn capture(self) -> &'static str {
        match self {
            PathKind::Root => "variable",
            PathKind::Name => "property",
            PathKind::Quoted => "string",
            PathKind::Index => "number",
            PathKind::Bracket => "punctuation.bracket",
            PathKind::Delimiter => "punctuation.delimiter",
            PathKind::Operator => "operator",
            PathKind::Error => "error",
        }
    }
}

/// A path as read.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathRead {
    /// Its class.
    pub class: Class,
    /// Its tokens, which cover it in order.
    pub tokens: Vec<Token<PathKind>>,
}

/// Reads a path: its class, with the first broken or unusual place, and its tokens (V7).
#[must_use]
#[verus_spec(r =>
    ensures
        r.class == class(s@),
        r.class matches Class::Broken { at } ==> at <= s@.len() && (s@.len() > 0 ==> at < s@.len()),
        r.class matches Class::Unusual { at } ==> at <= s@.len(),
        tiled(r.tokens@, s@, s@.len() as int),
)]
pub fn read_path(s: &[u8]) -> PathRead {
    let class = classify(s);
    let mut tokens = lex(s);
    if let Class::Broken { at } = class {
        mark(&mut tokens, s, at, PathKind::Error);
    }
    PathRead { class, tokens }
}

/// The class alone.
#[verus_spec(r =>
    ensures
        r == class(s@),
        r matches Class::Broken { at } ==> at <= s@.len() && (s@.len() > 0 ==> at < s@.len()),
        r matches Class::Unusual { at } ==> at <= s@.len(),
)]
pub(crate) fn classify(s: &[u8]) -> Class {
    if skip_space(s) == s.len() {
        return Class::Broken { at: 0 };
    }
    if let Some(at) = broken(s) {
        return Class::Broken { at };
    }
    match unusual(s) {
        Some(at) => Class::Unusual { at },
        None => Class::Plain,
    }
}

/// The byte at `i`, or 0 past the end (which no rule below looks for).
#[verus_spec(r => ensures r == byte(s@, i as int))]
fn get(s: &[u8], i: usize) -> u8 {
    if i < s.len() { s[i] } else { 0 }
}

/// The length of the white space character that starts at `i`; 0 when none does.
#[verus_spec(r =>
    ensures
        r == space_at(s@, i as int),
        r > 0 ==> i + r <= s@.len(),
)]
fn space_len(s: &[u8], i: usize) -> usize {
    if i >= s.len() {
        return 0;
    }
    let a = s[i];
    if a == 0x20 || (0x09 <= a && a <= 0x0D) {
        return 1;
    }
    let left = s.len() - i;
    if left >= 2 && a == 0xC2 && (s[i + 1] == 0x85 || s[i + 1] == 0xA0) {
        return 2;
    }
    if left >= 3 && wide_space(a, s[i + 1], s[i + 2]) {
        return 3;
    }
    0
}

/// Whether the three bytes are a white space character.
#[verus_spec(r => ensures r == is_wide_space(a, b, c))]
fn wide_space(a: u8, b: u8, c: u8) -> bool {
    (a == 0xE1 && b == 0x9A && c == 0x80)
        || (a == 0xE2
            && b == 0x80
            && ((0x80 <= c && c <= 0x8A) || c == 0xA8 || c == 0xA9 || c == 0xAF))
        || (a == 0xE2 && b == 0x81 && c == 0x9F)
        || (a == 0xE3 && b == 0x80 && c == 0x80)
}

/// Past the leading white space.
#[verus_spec(r =>
    ensures
        r == skip_spaces(s@, 0),
        r <= s@.len(),
)]
fn skip_space(s: &[u8]) -> usize {
    let _len = s.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            _len == s@.len(),
            skip_spaces(s@, 0) == skip_spaces(s@, i as int),
        ensures
            i <= s@.len(),
            space_at(s@, i as int) == 0,
            skip_spaces(s@, 0) == skip_spaces(s@, i as int),
        decreases s@.len() - i,
    ))]
    loop {
        let n = space_len(s, i);
        if n == 0 {
            break;
        }
        i += n;
    }
    i
}

/// The length without trailing white space.
#[verus_spec(r =>
    ensures
        r == strip_end(s@, s@.len() as int),
        r <= s@.len(),
)]
fn trimmed_end(s: &[u8]) -> usize {
    let mut j = s.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= s@.len(),
            strip_end(s@, s@.len() as int) == strip_end(s@, j as int),
        ensures
            j <= s@.len(),
            strip_end(s@, s@.len() as int) == j,
        decreases j,
    ))]
    loop {
        if j >= 1 && space_len(s, j - 1) == 1 {
            j -= 1;
        } else if j >= 2 && space_len(s, j - 2) == 2 {
            j -= 2;
        } else if j >= 3 && space_len(s, j - 3) == 3 {
            j -= 3;
        } else {
            break;
        }
    }
    j
}

/// The first broken place of a path that is not blank.
#[verus_spec(r =>
    ensures
        r matches Some(at) ==> broken_place(s@) == Some(at as int) && at < s@.len(),
        r is None ==> broken_place(s@) is None,
)]
fn broken(s: &[u8]) -> Option<usize> {
    let mut i = 0;
    let mut depth: usize = 0;
    let mut outer: usize = 0;
    let mut filter: usize = 0;
    let mut quote: u8 = 0;
    let mut escaped = false;
    let mut first: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            depth <= i,
            depth == scan(s@, i as int).opens.len(),
            depth > 0 ==> scan(s@, i as int).opens[0] == outer && outer < i,
            filter == scan(s@, i as int).filter,
            quote == scan(s@, i as int).quote,
            escaped == scan(s@, i as int).escaped,
            first matches Some(p) ==> scan(s@, i as int).first == Some(p as int) && p < i,
            first is None ==> scan(s@, i as int).first is None,
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        let mut here = false;
        if quote != 0 {
            if escaped {
                escaped = false;
            } else if c == b'\\' {
                escaped = true;
            } else if c == quote {
                quote = 0;
            }
        } else if c < 0x20 {
            here = filter == 0;
        } else if c == b'[' {
            here = filter == 0 && i + 1 < s.len() && s[i + 1] == b']';
            if depth == 0 {
                outer = i;
            }
            depth += 1;
        } else if c == b']' {
            if depth > 0 {
                if filter == depth {
                    filter = 0;
                }
                depth -= 1;
            } else {
                here = true;
            }
        } else if (c == b'\'' || c == b'"') && depth > 0 {
            quote = c;
        } else if c == b'?' && depth > 0 && filter == 0 {
            filter = depth;
        }
        if here && first.is_none() {
            first = Some(i);
        }
        i += 1;
    }
    if depth > 0 {
        first = earlier(first, outer);
    }
    let n = s.len();
    if n > 0 && s[n - 1] == b'.' {
        let dots = dots_start_of(s);
        first = earlier(first, dots);
    }
    first
}

/// The smaller of a place found and another.
#[verus_spec(r => ensures r matches Some(x) && x as int == least(first, at as int))]
fn earlier(first: Option<usize>, at: usize) -> Option<usize> {
    match first {
        Some(p) if p <= at => Some(p),
        _ => Some(at),
    }
}

/// Where the dots that end the path start.
#[verus_spec(r =>
    ensures
        r == dots_start(s@, s@.len() as int),
        r <= s@.len(),
        s@.len() > 0 && s@[s@.len() - 1] == b'.' ==> r < s@.len(),
)]
fn dots_start_of(s: &[u8]) -> usize {
    let mut j = s.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= s@.len(),
            dots_start(s@, s@.len() as int) == dots_start(s@, j as int),
            s@.len() > 0 && s@[s@.len() - 1] == b'.' ==> j <= s@.len(),
        decreases j,
    ))]
    while j > 0 && s[j - 1] == b'.' {
        j -= 1;
    }
    proof! {
        if s@.len() > 0 && s@[s@.len() - 1] == b'.' {
            lemma_dots(s@, s@.len() - 1);
        }
    }
    j
}

/// The first unusual place of a path that is not broken.
#[verus_spec(r =>
    ensures
        r matches Some(at) ==> unusual_place(s@) == Some(at as int) && at <= s@.len(),
        r is None ==> unusual_place(s@) is None,
)]
fn unusual(s: &[u8]) -> Option<usize> {
    if space_len(s, 0) > 0 {
        return Some(0);
    }
    let end = trimmed_end(s);
    if end != s.len() {
        return Some(end);
    }
    if get(s, 0) != b'$' {
        return Some(0);
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            i <= s@.len(),
            walk(s@, 1) == walk(s@, i as int),
            unusual_place(s@) == walk(s@, 1),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        match segment(s, i) {
            Some(j) => i = j,
            None => return Some(stop(s, i)),
        }
    }
    None
}

/// A byte that starts a member name: a letter, `_` or part of a non-ASCII character.
#[verus_spec(r => ensures r == name_first(b))]
pub(crate) fn starts_name(b: u8) -> bool {
    (b'a' <= b && b <= b'z') || (b'A' <= b && b <= b'Z') || b == b'_' || b >= 0x80
}

/// A decimal digit.
#[verus_spec(r => ensures r == digit(b))]
fn is_digit(b: u8) -> bool {
    b'0' <= b && b <= b'9'
}

/// A hexadecimal digit.
#[verus_spec(r => ensures r == hex(b))]
fn is_hex(b: u8) -> bool {
    is_digit(b) || (b'a' <= b && b <= b'f') || (b'A' <= b && b <= b'F')
}

/// Past the name characters from `i`.
#[verus_spec(r =>
    requires i <= s@.len(),
    ensures
        r == name_end(s@, i as int),
        i <= r <= s@.len(),
)]
pub(crate) fn name_stop(s: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= s@.len(),
            name_end(s@, i as int) == name_end(s@, j as int),
        decreases s@.len() - j,
    ))]
    while j < s.len() && (starts_name(s[j]) || is_digit(s[j])) {
        j += 1;
    }
    j
}

/// Past the digits from `i`.
#[verus_spec(r =>
    requires i <= s@.len(),
    ensures
        r == digits_end(s@, i as int),
        i <= r <= s@.len(),
)]
fn digits_stop(s: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= s@.len(),
            digits_end(s@, i as int) == digits_end(s@, j as int),
        decreases s@.len() - j,
    ))]
    while j < s.len() && is_digit(s[j]) {
        j += 1;
    }
    j
}

/// Whether four hexadecimal digits start at `i`.
#[verus_spec(r =>
    requires i <= s@.len(),
    ensures
        r == hex4(s@, i as int),
        r ==> i + 4 <= s@.len(),
)]
fn four_hex(s: &[u8], i: usize) -> bool {
    s.len() - i >= 4 && is_hex(s[i]) && is_hex(s[i + 1]) && is_hex(s[i + 2]) && is_hex(s[i + 3])
}

/// The length of the character or escape of a quoted name at `i`; 0 when none is there.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures
        r == unit(s@, i as int, q),
        i + r <= s@.len(),
)]
fn unit_len(s: &[u8], i: usize, q: u8) -> usize {
    let c = s[i];
    if c != b'\\' {
        if c == q || c < 0x20 {
            return 0;
        }
        return 1;
    }
    if s.len() - i < 2 {
        return 0;
    }
    let e = s[i + 1];
    if e == b'b'
        || e == b'f'
        || e == b'n'
        || e == b'r'
        || e == b't'
        || e == b'/'
        || e == b'\\'
        || e == q
    {
        return 2;
    }
    if e != b'u' || !four_hex(s, i + 2) {
        return 0;
    }
    let (a, b) = (s[i + 2], s[i + 3]);
    if !(a == b'd' || a == b'D') || (b'0' <= b && b <= b'7') {
        return 6;
    }
    if !high_surrogate(b) || s.len() - i < 12 {
        return 0;
    }
    if s[i + 6] == b'\\'
        && s[i + 7] == b'u'
        && four_hex(s, i + 8)
        && (s[i + 8] == b'd' || s[i + 8] == b'D')
        && low_surrogate(s[i + 9])
    {
        12
    } else {
        0
    }
}

/// The second digit of a high surrogate, after `D`.
#[verus_spec(r => ensures r == high(b))]
fn high_surrogate(b: u8) -> bool {
    b == b'8' || b == b'9' || b == b'a' || b == b'A' || b == b'b' || b == b'B'
}

/// The second digit of a low surrogate, after `D`.
#[verus_spec(r => ensures r == low(b))]
fn low_surrogate(b: u8) -> bool {
    (b'c' <= b && b <= b'f') || (b'C' <= b && b <= b'F')
}

/// Past the characters and escapes of a name quoted with `q` from `i`.
#[verus_spec(r =>
    requires i <= s@.len(),
    ensures
        r == quoted_end(s@, i as int, q),
        i <= r <= s@.len(),
)]
fn quoted_stop(s: &[u8], i: usize, q: u8) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= s@.len(),
            quoted_end(s@, i as int, q) == quoted_end(s@, j as int, q),
        ensures
            i <= j <= s@.len(),
            quoted_end(s@, i as int, q) == j,
        decreases s@.len() - j,
    ))]
    while j < s.len() {
        let n = unit_len(s, j, q);
        if n == 0 {
            break;
        }
        j += n;
    }
    j
}

/// Past the plain segment at `i`, when one is there.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures
        r matches Some(j) ==> segment_end(s@, i as int) == Some(j as int) && i < j <= s@.len(),
        r is None ==> segment_end(s@, i as int) is None,
)]
fn segment(s: &[u8], i: usize) -> Option<usize> {
    let n = s.len();
    if s[i] == b'.' {
        if n - i >= 2 && starts_name(s[i + 1]) {
            return Some(name_stop(s, i + 2));
        }
        return None;
    }
    if s[i] != b'[' || n - i < 2 {
        return None;
    }
    let a = s[i + 1];
    if is_digit(a) {
        let j = if a == b'0' {
            i + 2
        } else {
            digits_stop(s, i + 2)
        };
        return if j < n && s[j] == b']' {
            Some(j + 1)
        } else {
            None
        };
    }
    if a == b'\'' || a == b'"' {
        let j = quoted_stop(s, i + 2, a);
        if j < n && s[j] == a && n - j >= 2 && s[j + 1] == b']' {
            return Some(j + 2);
        }
    }
    None
}

/// The place where the segment at `i` stops being plain.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures
        r == fail(s@, i as int),
        r <= s@.len(),
)]
fn stop(s: &[u8], i: usize) -> usize {
    let n = s.len();
    if s[i] == b'.' {
        return if n - i >= 2 && s[i + 1] == b'.' {
            i
        } else {
            i + 1
        };
    }
    if s[i] != b'[' {
        return i;
    }
    if n - i < 2 || !(s[i + 1] == b'\'' || s[i + 1] == b'"') {
        return i + 1;
    }
    let q = s[i + 1];
    let e = quoted_stop(s, i + 2, q);
    if e < n && s[e] == q { e + 1 } else { e }
}

/// The tokens of a path.
#[verus_spec(r => ensures tiled(r@, s@, s@.len() as int))]
fn lex(s: &[u8]) -> Vec<Token<PathKind>> {
    let mut tokens = Vec::new();
    let mut i = 0;
    let mut depth: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            depth <= i,
            tiled(tokens@, s@, i as int),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        let mut end = i + 1;
        let kind = if c == b'$' {
            PathKind::Root
        } else if c == b'.' {
            PathKind::Delimiter
        } else if c == b'[' {
            depth += 1;
            PathKind::Bracket
        } else if c == b']' {
            depth = depth.saturating_sub(1);
            PathKind::Bracket
        } else if (c == b'\'' || c == b'"') && depth > 0 {
            end = string_stop(s, i);
            PathKind::Quoted
        } else if starts_name(c) {
            end = name_stop(s, i + 1);
            PathKind::Name
        } else if is_digit(c) {
            end = digits_stop(s, i + 1);
            PathKind::Index
        } else {
            PathKind::Operator
        };
        i = push(&mut tokens, s, kind, i, end);
    }
    tokens
}

/// Past the quote that closes the string opening at `i`, or the end.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures i < r <= s@.len(),
)]
fn string_stop(s: &[u8], i: usize) -> usize {
    let q = s[i];
    let mut j = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < j <= s@.len(),
        decreases s@.len() - j,
    ))]
    while j < s.len() {
        if s[j] == q {
            return j + 1;
        }
        if s[j] == b'\\' && s.len() - j >= 2 {
            j += 2;
        } else {
            j += 1;
        }
    }
    j
}

verus! {

// ---- The classes, in the spec's sentences ----
/// "Plain, no finding", "Broken, the error `wiz_filter_path`" ("The path is empty or only
/// white space" is at 0) or "Unusual, the warning `wiz_filter_path_unusual`: any other
/// path".
pub open spec fn class(s: Seq<u8>) -> Class {
    if skip_spaces(s, 0) == s.len() {
        Class::Broken { at: 0 }
    } else {
        match broken_place(s) {
            Some(at) => Class::Broken { at: at as usize },
            None => match unusual_place(s) {
                Some(at) => Class::Unusual { at: at as usize },
                None => Class::Plain,
            },
        }
    }
}

/// The byte at `i`, 0 outside.
pub open spec fn byte(s: Seq<u8>, i: int) -> u8 {
    if 0 <= i < s.len() {
        s[i]
    } else {
        0
    }
}

/// The three-byte characters of Unicode's `White_Space`: U+1680, U+2000 to U+200A, U+2028,
/// U+2029, U+202F, U+205F and U+3000.
pub open spec fn is_wide_space(a: u8, b: u8, c: u8) -> bool {
    ||| a == 0xE1 && b == 0x9A && c == 0x80
    ||| a == 0xE2 && b == 0x80 && (0x80 <= c <= 0x8A || c == 0xA8 || c == 0xA9 || c == 0xAF)
    ||| a == 0xE2 && b == 0x81 && c == 0x9F
    ||| a == 0xE3 && b == 0x80 && c == 0x80
}

/// The UTF-8 length of the white space character at `i` (Unicode's `White_Space`: U+0009
/// to U+000D, U+0020, U+0085, U+00A0 and the three-byte ones), else 0.
pub open spec fn space_at(s: Seq<u8>, i: int) -> int {
    let a = byte(s, i);
    if !(0 <= i < s.len()) {
        0
    } else if a == 0x20 || 0x09 <= a <= 0x0D {
        1
    } else if i + 2 <= s.len() && a == 0xC2 && (s[i + 1] == 0x85 || s[i + 1] == 0xA0) {
        2
    } else if i + 3 <= s.len() && is_wide_space(a, s[i + 1], s[i + 2]) {
        3
    } else {
        0
    }
}

/// Past the leading white space from `i`.
pub open spec fn skip_spaces(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && space_at(s, i) > 0 {
        skip_spaces(s, i + space_at(s, i))
    } else {
        i
    }
}

/// The length of `s[..j]` without its trailing white space.
pub open spec fn strip_end(s: Seq<u8>, j: int) -> int
    decreases j,
{
    if j >= 1 && space_at(s, j - 1) == 1 {
        strip_end(s, j - 1)
    } else if j >= 2 && space_at(s, j - 2) == 2 {
        strip_end(s, j - 2)
    } else if j >= 3 && space_at(s, j - 3) == 3 {
        strip_end(s, j - 3)
    } else {
        j
    }
}

/// What is open while reading a path for its broken places.
pub struct Scan {
    /// The places of the `[` not yet closed.
    pub opens: Seq<int>,
    /// The number of open brackets where a filter's `?` stands; 0 outside one.
    pub filter: int,
    /// The quote of the open quoted name, or 0.
    pub quote: u8,
    /// Whether the last byte of the quoted name escapes this one.
    pub escaped: bool,
    /// The first stray `]`, empty bracket or control character.
    pub first: Option<int>,
}

/// Records the place `i`, unless one came before.
pub open spec fn noted(st: Scan, i: int) -> Scan {
    Scan {
        first: if st.first is None {
            Some(i)
        } else {
            st.first
        },
        ..st
    }
}

/// Reads the byte at `i`.
pub open spec fn step(s: Seq<u8>, st: Scan, i: int) -> Scan {
    let c = s[i];
    let depth = st.opens.len() as int;
    if st.quote != 0 {
        // "a quoted name" holds anything; "a quoted name is not closed" is its open `[`
        if st.escaped {
            Scan { escaped: false, ..st }
        } else if c == b'\\' {
            Scan { escaped: true, ..st }
        } else if c == st.quote {
            Scan { quote: 0, ..st }
        } else {
            st
        }
    } else if c < 0x20 {
        // "it holds a control character (below U+0020) outside a quoted name"; "After a
        // `?` inside a bracket, only the balance of brackets and quotes is read"
        if st.filter == 0 {
            noted(st, i)
        } else {
            st
        }
    } else if c == b'[' {
        // "a segment is an empty bracket (`$[]`, `$.a[]`)"
        let next = if st.filter == 0 && byte(s, i + 1) == b']' {
            noted(st, i)
        } else {
            st
        };
        Scan { opens: st.opens.push(i), ..next }
    } else if c == b']' {
        // "a `]` was not opened"
        if depth > 0 {
            Scan {
                opens: st.opens.drop_last(),
                filter: if st.filter == depth {
                    0
                } else {
                    st.filter
                },
                ..st
            }
        } else {
            noted(st, i)
        }
    } else if (c == b'\'' || c == b'"') && depth > 0 {
        // "Quotes open a name only inside brackets"
        Scan { quote: c, ..st }
    } else if c == b'?' && depth > 0 && st.filter == 0 {
        Scan { filter: depth, ..st }
    } else {
        st
    }
}

/// The state after `s[..i]`.
pub open spec fn scan(s: Seq<u8>, i: int) -> Scan
    decreases i,
{
    if i <= 0 {
        Scan { opens: Seq::empty(), filter: 0, quote: 0, escaped: false, first: None }
    } else {
        step(s, scan(s, i - 1), i - 1)
    }
}

/// The smaller of a place and another.
pub open spec fn least(first: Option<usize>, at: int) -> int {
    match first {
        Some(p) if p <= at => p as int,
        _ => at,
    }
}

/// The smaller of two places.
pub open spec fn min_place(a: Option<int>, b: int) -> Option<int> {
    match a {
        Some(p) if p <= b => a,
        _ => Some(b),
    }
}

/// Where the dots that end `s[..j]` start.
pub open spec fn dots_start(s: Seq<u8>, j: int) -> int
    decreases j,
{
    if j > 0 && s[j - 1] == b'.' {
        dots_start(s, j - 1)
    } else {
        j
    }
}

/// "The finding names the first such place [..]: the unclosed `[` or quote, the stray `]`,
/// the empty bracket's `[`, the final `.`, or the control character." An unclosed quote is
/// inside an unclosed bracket, which comes first.
pub open spec fn broken_place(s: Seq<u8>) -> Option<int> {
    let st = scan(s, s.len() as int);
    let open = if st.opens.len() > 0 {
        min_place(st.first, st.opens[0])
    } else {
        st.first
    };
    // "the path ends with `.` or `..`"
    if s.len() > 0 && s.last() == b'.' {
        min_place(open, dots_start(s, s.len() as int))
    } else {
        open
    }
}

/// "a letter, `_` or a non-ASCII character"
pub open spec fn name_first(b: u8) -> bool {
    b'a' <= b <= b'z' || b'A' <= b <= b'Z' || b == b'_' || b >= 0x80
}

/// A decimal digit.
pub open spec fn digit(b: u8) -> bool {
    b'0' <= b <= b'9'
}

/// A hexadecimal digit.
pub open spec fn hex(b: u8) -> bool {
    digit(b) || b'a' <= b <= b'f' || b'A' <= b <= b'F'
}

/// "then those or digits"
pub open spec fn name_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && (name_first(s[i]) || digit(s[i])) {
        name_end(s, i + 1)
    } else {
        i
    }
}

/// Past the digits from `i`.
pub open spec fn digits_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && digit(s[i]) {
        digits_end(s, i + 1)
    } else {
        i
    }
}

/// Four hexadecimal digits at `i`.
pub open spec fn hex4(s: Seq<u8>, i: int) -> bool {
    i + 4 <= s.len() && hex(s[i]) && hex(s[i + 1]) && hex(s[i + 2]) && hex(s[i + 3])
}

/// `D8` to `DB` starts a high surrogate.
pub open spec fn high(b: u8) -> bool {
    b == b'8' || b == b'9' || b == b'a' || b == b'A' || b == b'b' || b == b'B'
}

/// `DC` to `DF` starts a low surrogate.
pub open spec fn low(b: u8) -> bool {
    b'c' <= b <= b'f' || b'C' <= b <= b'F'
}

/// The length of one character or escape of a name quoted with `q`, "with RFC 9535's
/// escapes in it": `\b \f \n \r \t \/ \\`, the quote, `\uXXXX` outside the surrogates or
/// a surrogate pair; 0 for anything else.
pub open spec fn unit(s: Seq<u8>, i: int, q: u8) -> int {
    let c = s[i];
    if c != b'\\' {
        if c == q || c < 0x20 {
            0
        } else {
            1
        }
    } else if i + 2 > s.len() {
        0
    } else {
        let e = s[i + 1];
        if e == b'b' || e == b'f' || e == b'n' || e == b'r' || e == b't' || e == b'/' || e == b'\\'
            || e == q {
            2
        } else if e != b'u' || !hex4(s, i + 2) {
            0
        } else if !(s[i + 2] == b'd' || s[i + 2] == b'D') || b'0' <= s[i + 3] <= b'7' {
            6
        } else if high(s[i + 3]) && i + 12 <= s.len() && s[i + 6] == b'\\' && s[i + 7] == b'u'
            && hex4(s, i + 8) && (s[i + 8] == b'd' || s[i + 8] == b'D') && low(s[i + 9]) {
            12
        } else {
            0
        }
    }
}

/// Past the characters and escapes of a quoted name from `i`.
pub open spec fn quoted_end(s: Seq<u8>, i: int, q: u8) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && unit(s, i, q) > 0 {
        quoted_end(s, i + unit(s, i, q), q)
    } else {
        i
    }
}

/// "each `.` and a name [..], `[` and a non-negative decimal index without leading zeros
/// and `]`, or `[` and a name quoted with `'` or `"` and `]`": past the segment at `i`.
pub open spec fn segment_end(s: Seq<u8>, i: int) -> Option<int> {
    let a = byte(s, i + 1);
    if byte(s, i) == b'.' {
        if i + 2 <= s.len() && name_first(a) {
            Some(name_end(s, i + 2))
        } else {
            None
        }
    } else if byte(s, i) != b'[' {
        None
    } else if digit(a) {
        let j = if a == b'0' {
            i + 2
        } else {
            digits_end(s, i + 2)
        };
        if j < s.len() && s[j] == b']' {
            Some(j + 1)
        } else {
            None
        }
    } else if a == b'\'' || a == b'"' {
        let j = quoted_end(s, i + 2, a);
        if j + 2 <= s.len() && s[j] == a && s[j + 1] == b']' {
            Some(j + 2)
        } else {
            None
        }
    } else {
        None
    }
}

/// The place where the segment at `i` stops being plain: a descendant `..`, what follows
/// a `.`, what follows a `[`, the first byte no quoted name takes, or the byte itself.
pub open spec fn fail(s: Seq<u8>, i: int) -> int {
    let a = byte(s, i + 1);
    if s[i] == b'.' {
        if a == b'.' {
            i
        } else {
            i + 1
        }
    } else if s[i] != b'[' {
        i
    } else if !(a == b'\'' || a == b'"') {
        i + 1
    } else {
        let e = quoted_end(s, i + 2, a);
        if e < s.len() && s[e] == a {
            e + 1
        } else {
            e
        }
    }
}

/// "then any number of segments": the first place from `i` that is not one.
pub open spec fn walk(s: Seq<u8>, i: int) -> Option<int>
    decreases s.len() - i,
{
    if 0 <= i < s.len() {
        match segment_end(s, i) {
            Some(j) if i < j <= s.len() => walk(s, j),
            _ => Some(fail(s, i)),
        }
    } else {
        None
    }
}

/// "any other path, such as one that does not start with `$`, one with white space around
/// it" or one with something that is no plain segment.
pub open spec fn unusual_place(s: Seq<u8>) -> Option<int> {
    let end = strip_end(s, s.len() as int);
    if space_at(s, 0) > 0 {
        Some(0)
    } else if end != s.len() {
        Some(end)
    } else if byte(s, 0) != b'$' {
        Some(0)
    } else {
        walk(s, 1)
    }
}

proof fn lemma_dots(s: Seq<u8>, j: int)
    requires
        0 <= j,
    ensures
        dots_start(s, j) <= j,
    decreases j,
{
    if j > 0 && s[j - 1] == b'.' {
        lemma_dots(s, j - 1);
    }
}

} // verus!
