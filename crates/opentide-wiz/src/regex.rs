//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, "Regular expressions" and Verification V8.
//!
//! A pattern, read into one of three classes: broken in every common dialect, unusual, or
//! neither, and split into tokens for a highlighter. [`read_regex`] returns exactly the
//! class `class` defines.
//!
//! "A class closed under either reading of a first `]` is not broken": a pattern is read
//! with a class's first `]` as a member (with POSIX classes and `\Q` inside classes, as
//! RE2, PCRE and Java do), and when that reading is broken, again as JavaScript does,
//! where the first `]` closes the class. It is broken only when both are.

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

/// What a token of a pattern is.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegexKind {
    /// A group's parenthesis or a class's bracket.
    Bracket,
    /// `*`, `+`, `?` or `{n,m}`.
    Quantifier,
    /// `|`.
    Alternation,
    /// `^`, `$`, `.`, and a class's negation.
    Operator,
    /// `\` and the character after it.
    Escape,
    /// A character that stands for itself, or `\Q` to `\E`.
    Literal,
    /// A `(?#…)` comment group.
    Comment,
    /// The token at the broken place.
    Error,
}

impl RegexKind {
    /// The `HighlightSpec` capture (`highlights/spec.toml`).
    #[must_use]
    pub fn capture(self) -> &'static str {
        match self {
            RegexKind::Bracket => "punctuation.bracket",
            RegexKind::Quantifier | RegexKind::Alternation | RegexKind::Operator => "operator",
            RegexKind::Escape => "constant",
            RegexKind::Literal => "string",
            RegexKind::Comment => "comment",
            RegexKind::Error => "error",
        }
    }
}

/// A pattern as read.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegexRead {
    /// Its class; [`Class::Plain`] is no finding.
    pub class: Class,
    /// Its tokens, which cover it in order.
    pub tokens: Vec<Token<RegexKind>>,
}

/// What one reading of a pattern found.
#[verus_verify]
#[derive(Clone, Copy)]
struct Reading {
    broken: Option<usize>,
    unusual: Option<usize>,
    free: bool,
}

/// What one byte, or the construct it starts, says.
#[verus_verify]
#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts of one byte"
)]
struct Step {
    next: usize,
    broken: bool,
    unusual: bool,
    open: bool,
    close: bool,
    free: bool,
    bar: bool,
}

/// Reads a pattern: its class, with the first broken or unusual place, and its tokens (V8).
#[must_use]
#[verus_spec(r =>
    ensures
        r.class == class(s@),
        r.class matches Class::Broken { at } ==> at < s@.len(),
        r.class matches Class::Unusual { at } ==> at <= s@.len(),
        tiled(r.tokens@, s@, s@.len() as int),
)]
pub fn read_regex(s: &[u8]) -> RegexRead {
    let class = classify(s);
    let mut tokens = lex(s);
    if let Class::Broken { at } = class {
        mark(&mut tokens, s, at, RegexKind::Error);
    }
    RegexRead { class, tokens }
}

/// The class alone.
#[verus_spec(r =>
    ensures
        r == class(s@),
        r matches Class::Broken { at } ==> at < s@.len(),
        r matches Class::Unusual { at } ==> at <= s@.len(),
)]
fn classify(s: &[u8]) -> Class {
    if s.is_empty() {
        return Class::Unusual { at: 0 };
    }
    let first = read(s, false);
    let Some(at) = first.broken else {
        return match first.unusual {
            Some(at) => Class::Unusual { at },
            None => Class::Plain,
        };
    };
    if first.free {
        return Class::Unusual {
            at: earlier(first.unusual, at),
        };
    }
    let second = read(s, true);
    if second.broken.is_some() && !second.free {
        return Class::Broken { at };
    }
    match (second.broken, second.unusual) {
        (Some(b), u) => Class::Unusual { at: earlier(u, b) },
        (None, Some(u)) => Class::Unusual { at: u },
        (None, None) => Class::Plain,
    }
}

/// The smaller of a place found and another.
#[verus_spec(r => ensures r == least(first, at))]
fn earlier(first: Option<usize>, at: usize) -> usize {
    match first {
        Some(p) if p <= at => p,
        _ => at,
    }
}

/// One reading of a pattern.
#[verus_spec(r =>
    ensures
        r.broken == broken_of(run(s@, js, start())),
        r.unusual == run(s@, js, start()).unusual,
        r.free == run(s@, js, start()).free,
        r.broken matches Some(at) ==> at < s@.len(),
        r.unusual matches Some(at) ==> at < s@.len(),
)]
fn read(s: &[u8], js: bool) -> Reading {
    let mut i = 0;
    let mut depth: usize = 0;
    let mut outer: usize = 0;
    let mut free = false;
    let mut first = true;
    let mut broken: Option<usize> = None;
    let mut unusual: Option<usize> = None;
    proof_decl! { let ghost mut st = start(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            st.at == i,
            depth <= i,
            depth == st.opens.len(),
            depth > 0 ==> st.opens[0] == outer && outer < i,
            free == st.free,
            first == st.first,
            broken == st.broken,
            unusual == st.unusual,
            broken matches Some(at) ==> at < i,
            unusual matches Some(at) ==> at < i,
            run(s@, js, st) == run(s@, js, start()),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let step = step_at(s, i, first, js);
        proof_decl! { let ghost before = st; }
        if step.broken && broken.is_none() {
            broken = Some(i);
        }
        if step.unusual && unusual.is_none() {
            unusual = Some(i);
        }
        free = free || step.free;
        if step.open {
            if depth == 0 {
                outer = i;
            }
            depth += 1;
        }
        if step.close {
            if depth > 0 {
                depth -= 1;
            } else if broken.is_none() {
                broken = Some(i);
            }
        }
        first = step.bar;
        proof! {
            st = after(s@, js, before);
            assert(run(s@, js, before) == run(s@, js, st));
        }
        i = step.next;
    }
    proof! { assert(run(s@, js, st) == st); }
    if depth > 0 {
        broken = Some(earlier(broken, outer));
    }
    Reading {
        broken,
        unusual,
        free,
    }
}

/// The byte `k` after `i`, or 0 past the end.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures r == byte(s@, i + k),
)]
fn peek(s: &[u8], i: usize, k: usize) -> u8 {
    if k < s.len() - i { s[i + k] } else { 0 }
}

/// Past the `\E` that ends the quoting from `from`, or the end.
#[verus_spec(r =>
    requires from <= s@.len(),
    ensures
        r == quote_stop(s@, from as int),
        from <= r <= s@.len(),
)]
fn past_quoting(s: &[u8], from: usize) -> usize {
    let mut j = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= j <= s@.len(),
            quote_stop(s@, from as int) == quote_stop(s@, j as int),
        decreases s@.len() - j,
    ))]
    while s.len() - j >= 2 {
        if s[j] == b'\\' && s[j + 1] == b'E' {
            return j + 2;
        }
        j += 1;
    }
    s.len()
}

/// An ASCII letter.
#[verus_spec(r => ensures r == letter(b))]
fn is_letter(b: u8) -> bool {
    (b'a' <= b && b <= b'z') || (b'A' <= b && b <= b'Z')
}

/// Past the POSIX class (`[:alpha:]`) that starts at `i`, when one does.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures
        r matches Some(j) ==> posix_end(s@, i as int) == Some(j as int) && i < j <= s@.len(),
        r is None ==> posix_end(s@, i as int) is None,
)]
fn past_posix(s: &[u8], i: usize) -> Option<usize> {
    if s[i] != b'[' || peek(s, i, 1) != b':' {
        return None;
    }
    let mut j = i + 2;
    if j < s.len() && s[j] == b'^' {
        j += 1;
    }
    let letters = j;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            letters <= j <= s@.len(),
            letters_end(s@, letters as int) == letters_end(s@, j as int),
        decreases s@.len() - j,
    ))]
    while j < s.len() && is_letter(s[j]) {
        j += 1;
    }
    if j > letters && s.len() - j >= 2 && s[j] == b':' && s[j + 1] == b']' {
        Some(j + 2)
    } else {
        None
    }
}

/// Past the `]` that closes the class opening at `i`, when one does.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures
        r matches Some(e) ==> class_end(s@, i as int, js) == Some(e as int) && i + 2 <= e <= s@.len(),
        r is None ==> class_end(s@, i as int, js) is None,
)]
fn past_class(s: &[u8], i: usize, js: bool) -> Option<usize> {
    let mut j = i + 1;
    if j < s.len() && s[j] == b'^' {
        j += 1;
    }
    if j < s.len() && s[j] == b']' {
        if js {
            return Some(j + 1);
        }
        j += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < j <= s@.len(),
            class_end(s@, i as int, js) == class_rest(s@, j as int, js),
        decreases s@.len() - j,
    ))]
    while j < s.len() {
        let c = s[j];
        if c == b'\\' {
            if !js && peek(s, j, 1) == b'Q' {
                j = past_quoting(s, j + 2);
            } else if s.len() - j >= 2 {
                j += 2;
            } else {
                j = s.len();
            }
        } else if c == b']' {
            return Some(j + 1);
        } else {
            let posix = if js { None } else { past_posix(s, j) };
            match posix {
                Some(e) => j = e,
                None => j += 1,
            }
        }
    }
    None
}

/// Past the `)` that closes the comment group at `i`, when one does.
#[verus_spec(r =>
    requires i + 3 <= s@.len(),
    ensures
        r matches Some(e) ==> comment_end(s@, i + 3) == Some(e as int) && i + 3 < e <= s@.len(),
        r is None ==> comment_end(s@, i + 3) is None,
)]
fn past_comment(s: &[u8], i: usize) -> Option<usize> {
    let len = s.len();
    let mut j = i + 3;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 3 <= j <= s@.len(),
            len == s@.len(),
            comment_end(s@, i + 3) == comment_end(s@, j as int),
        decreases s@.len() - j,
    ))]
    while j < len {
        if s[j] == b')' {
            return Some(j + 1);
        }
        j += 1;
    }
    None
}

/// Whether the group at `i` is a flag group that turns on free spacing.
#[verus_spec(r =>
    requires i + 2 <= s@.len(),
    ensures r == flags_free(s@, i + 2, false, false),
)]
fn turns_free(s: &[u8], i: usize) -> bool {
    let len = s.len();
    let mut j = i + 2;
    let mut x = false;
    let mut off = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= s@.len(),
            len == s@.len(),
            flags_free(s@, i + 2, false, false) == flags_free(s@, j as int, x, off),
        decreases s@.len() - j,
    ))]
    while j < len {
        let c = s[j];
        if c == b':' || c == b')' {
            return x;
        }
        if c == b'-' {
            off = true;
        } else if is_letter(c) || c == b'^' {
            x = x || (c == b'x' && !off);
        } else {
            return false;
        }
        j += 1;
    }
    false
}

/// What the byte at `i`, or the construct it starts, says.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures
        r == step_of(s@, i as int, first, js),
        i < r.next <= s@.len(),
)]
fn step_at(s: &[u8], i: usize, first: bool, js: bool) -> Step {
    let c = s[i];
    let mut step = Step {
        next: i + 1,
        broken: false,
        unusual: false,
        open: false,
        close: false,
        free: false,
        bar: false,
    };
    if c == b'\\' {
        if s.len() - i < 2 {
            step.broken = true;
        } else if s[i + 1] == b'Q' {
            step.next = past_quoting(s, i + 2);
        } else {
            let d = s[i + 1];
            step.unusual = (b'1' <= d && d <= b'9') || (d == b'k' && peek(s, i, 2) == b'<');
            step.next = i + 2;
        }
    } else if c == b'[' {
        match past_class(s, i, js) {
            Some(e) => step.next = e,
            None => {
                step.broken = true;
                step.next = s.len();
            }
        }
    } else if c == b'(' {
        let (a, b) = (peek(s, i, 1), peek(s, i, 2));
        if a == b'?' && b == b'#' {
            match past_comment(s, i) {
                Some(e) => step.next = e,
                None => {
                    step.broken = true;
                    step.next = s.len();
                }
            }
        } else {
            step.open = true;
            if a == b'?' {
                step.next = i + 2;
                step.unusual =
                    b == b'=' || b == b'!' || b == b'>' || (b == b'<' && behind(peek(s, i, 3)));
                step.free = turns_free(s, i);
            }
        }
    } else if c == b')' {
        step.close = true;
    } else if c == b'*' || c == b'+' || c == b'?' {
        step.broken = first;
        if peek(s, i, 1) == b'+' {
            step.unusual = true;
            step.next = i + 2;
        }
    } else {
        step.bar = c == b'|';
    }
    step
}

/// What follows `(?<` in a lookbehind.
#[verus_spec(r => ensures r == (b == b'=' || b == b'!'))]
fn behind(b: u8) -> bool {
    b == b'=' || b == b'!'
}

/// Past the `{n}`, `{n,}` or `{n,m}` at `i`, when one is there.
#[verus_spec(r =>
    requires i < s@.len(),
    ensures r matches Some(e) ==> i < e <= s@.len(),
)]
fn past_count(s: &[u8], i: usize) -> Option<usize> {
    if s[i] != b'{' {
        return None;
    }
    let mut j = i + 1;
    let mut digits = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < j <= s@.len(),
        decreases s@.len() - j,
    ))]
    while j < s.len() {
        let c = s[j];
        if b'0' <= c && c <= b'9' {
            digits = true;
        } else if c == b'}' {
            return if digits { Some(j + 1) } else { None };
        } else if c != b',' || !digits {
            return None;
        }
        j += 1;
    }
    None
}

/// The tokens of a pattern. `close` is where the open class's `]` stands, 0 outside one.
#[verus_spec(r => ensures tiled(r@, s@, s@.len() as int))]
fn lex(s: &[u8]) -> Vec<Token<RegexKind>> {
    let mut tokens = Vec::new();
    let mut i = 0;
    let mut close = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            tiled(tokens@, s@, i as int),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        let mut end = i + 1;
        let kind = if c == b'\\' {
            if s.len() - i >= 2 && s[i + 1] == b'Q' {
                end = past_quoting(s, i + 2);
                RegexKind::Literal
            } else {
                if s.len() - i >= 2 {
                    end = i + 2;
                }
                RegexKind::Escape
            }
        } else if i < close {
            if c == b'^' && i > 0 && s[i - 1] == b'[' {
                RegexKind::Operator
            } else {
                RegexKind::Literal
            }
        } else if close != 0 && i == close {
            close = 0;
            RegexKind::Bracket
        } else if c == b'[' {
            let e = match past_class(s, i, false) {
                Some(e) => Some(e),
                None => past_class(s, i, true),
            };
            if let Some(e) = e {
                close = e - 1;
            }
            RegexKind::Bracket
        } else if c == b'(' {
            let mut kind = RegexKind::Bracket;
            #[expect(
                clippy::collapsible_if,
                reason = "Verus does not support `let` in a condition"
            )]
            if peek(s, i, 1) == b'?' && peek(s, i, 2) == b'#' {
                if let Some(e) = past_comment(s, i) {
                    end = e;
                    kind = RegexKind::Comment;
                }
            }
            kind
        } else if c == b')' {
            RegexKind::Bracket
        } else if c == b'*' || c == b'+' || c == b'?' {
            RegexKind::Quantifier
        } else if c == b'|' {
            RegexKind::Alternation
        } else if c == b'^' || c == b'$' || c == b'.' {
            RegexKind::Operator
        } else if let Some(e) = past_count(s, i) {
            end = e;
            RegexKind::Quantifier
        } else {
            RegexKind::Literal
        };
        i = push(&mut tokens, s, kind, i, end);
    }
    tokens
}

verus! {

// ---- The classes, in the spec's sentences ----
/// "An empty pattern" is unusual. "Broken, the error `wiz_filter_regex`: what every common
/// dialect [..] refuses", so under both readings of a first `]`; "a pattern that turns on
/// free spacing [..] gives warnings in place of these errors". Anything else is unusual or
/// "gives no finding".
pub open spec fn class(s: Seq<u8>) -> Class {
    let first = run(s, false, start());
    let second = run(s, true, start());
    if s.len() == 0 {
        Class::Unusual { at: 0 }
    } else if broken_of(first) is None {
        reading_class(first)
    } else if first.free {
        reading_class(first)
    } else if broken_of(second) is Some && !second.free {
        Class::Broken { at: broken_of(first)->Some_0 }
    } else {
        reading_class(second)
    }
}

/// A reading that does not refuse the pattern: its first place, if any, is a warning.
pub open spec fn reading_class(st: Pattern) -> Class {
    match (broken_of(st), st.unusual) {
        (Some(b), u) => Class::Unusual { at: least(u, b) },
        (None, Some(u)) => Class::Unusual { at: u },
        (None, None) => Class::Plain,
    }
}

/// The smaller of a place found and another.
pub open spec fn least(first: Option<usize>, at: usize) -> usize {
    match first {
        Some(p) if p <= at => p,
        _ => at,
    }
}

/// "A `(` is not closed": the outermost one, or an earlier broken place.
pub open spec fn broken_of(st: Pattern) -> Option<usize> {
    if st.opens.len() > 0 {
        Some(least(st.broken, st.opens[0] as usize))
    } else {
        st.broken
    }
}

/// What is known while reading a pattern.
pub struct Pattern {
    /// The next byte.
    pub at: int,
    /// The places of the `(` not yet closed.
    pub opens: Seq<int>,
    /// Whether free spacing was turned on.
    pub free: bool,
    /// Whether this is "the start of the pattern or right after `|`".
    pub first: bool,
    /// The first broken place.
    pub broken: Option<usize>,
    /// The first unusual place.
    pub unusual: Option<usize>,
}

/// Before the first byte.
pub open spec fn start() -> Pattern {
    Pattern { at: 0, opens: Seq::empty(), free: false, first: true, broken: None, unusual: None }
}

/// The state after what starts at `st.at`.
spec fn after(s: Seq<u8>, js: bool, st: Pattern) -> Pattern {
    let i = st.at;
    let step = step_of(s, i, st.first, js);
    // "a `(` is not closed or a `)` was not opened"
    let stray = step.close && st.opens.len() == 0;
    Pattern {
        at: step.next as int,
        opens: if step.open {
            st.opens.push(i)
        } else if step.close && st.opens.len() > 0 {
            st.opens.drop_last()
        } else {
            st.opens
        },
        free: st.free || step.free,
        first: step.bar,
        broken: if st.broken is None && (step.broken || stray) {
            Some(i as usize)
        } else {
            st.broken
        },
        unusual: if st.unusual is None && step.unusual {
            Some(i as usize)
        } else {
            st.unusual
        },
    }
}

/// The state at the end.
pub closed spec fn run(s: Seq<u8>, js: bool, st: Pattern) -> Pattern
    decreases s.len() - st.at,
{
    if 0 <= st.at < s.len() && st.at < after(s, js, st).at <= s.len() {
        run(s, js, after(s, js, st))
    } else {
        st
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

/// An ASCII letter.
pub open spec fn letter(b: u8) -> bool {
    b'a' <= b <= b'z' || b'A' <= b <= b'Z'
}

/// "Text between `\Q` and `\E`": past the `\E`, or the end.
pub open spec fn quote_stop(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if i + 2 > s.len() {
        s.len() as int
    } else if s[i] == b'\\' && s[i + 1] == b'E' {
        i + 2
    } else {
        quote_stop(s, i + 1)
    }
}

/// Past the letters from `i`.
pub open spec fn letters_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && letter(s[i]) {
        letters_end(s, i + 1)
    } else {
        i
    }
}

/// "a POSIX class inside a class (`[[:alpha:]]`)": past `[:name:]` or `[:^name:]` at `i`.
pub open spec fn posix_end(s: Seq<u8>, i: int) -> Option<int> {
    let k = if byte(s, i + 2) == b'^' {
        i + 3
    } else {
        i + 2
    };
    let j = letters_end(s, k);
    if byte(s, i) == b'[' && byte(s, i + 1) == b':' && j > k && byte(s, j) == b':' && byte(s, j + 1)
        == b']' {
        Some(j + 2)
    } else {
        None
    }
}

/// Past the `]` that closes a class whose members go on at `j`: "a `[` has no unescaped
/// `]` after it" is `None`.
pub open spec fn class_rest(s: Seq<u8>, j: int, js: bool) -> Option<int>
    decreases s.len() - j,
{
    if !(0 <= j < s.len()) {
        None
    } else if s[j] == b'\\' {
        let k = if !js && byte(s, j + 1) == b'Q' {
            quote_stop(s, j + 2)
        } else if j + 2 <= s.len() {
            j + 2
        } else {
            s.len() as int
        };
        if j < k <= s.len() {
            class_rest(s, k, js)
        } else {
            None
        }
    } else if s[j] == b']' {
        Some(j + 1)
    } else {
        let k = match posix_end(s, j) {
            Some(e) if !js && j < e <= s.len() => e,
            _ => j + 1,
        };
        class_rest(s, k, js)
    }
}

/// The end of the class opening at `i`: "a class's first `]` (`[]a]`, `[^]a]`)" is a
/// member, except in JavaScript's reading (`js`), where it closes the class.
pub open spec fn class_end(s: Seq<u8>, i: int, js: bool) -> Option<int> {
    let j = if byte(s, i + 1) == b'^' {
        i + 2
    } else {
        i + 1
    };
    if byte(s, j) == b']' {
        if js {
            Some(j + 1)
        } else {
            class_rest(s, j + 1, js)
        }
    } else {
        class_rest(s, j, js)
    }
}

/// "a comment group (`(?#…)`)": past its `)`.
pub open spec fn comment_end(s: Seq<u8>, j: int) -> Option<int>
    decreases s.len() - j,
{
    if !(0 <= j < s.len()) {
        None
    } else if s[j] == b')' {
        Some(j + 1)
    } else {
        comment_end(s, j + 1)
    }
}

/// "a flag group holding `x`": the letters after `(?` up to `:` or `)` turn `x` on, before
/// any `-`.
pub open spec fn flags_free(s: Seq<u8>, j: int, x: bool, off: bool) -> bool
    decreases s.len() - j,
{
    if !(0 <= j < s.len()) {
        false
    } else if s[j] == b':' || s[j] == b')' {
        x
    } else if s[j] == b'-' {
        flags_free(s, j + 1, x, true)
    } else if letter(s[j]) || s[j] == b'^' {
        flags_free(s, j + 1, x || (s[j] == b'x' && !off), off)
    } else {
        false
    }
}

/// A step that says nothing and goes to `next`.
spec fn silent(next: int) -> Step {
    Step {
        next: next as usize,
        broken: false,
        unusual: false,
        open: false,
        close: false,
        free: false,
        bar: false,
    }
}

/// What the construct at `i` says.
spec fn step_of(s: Seq<u8>, i: int, first: bool, js: bool) -> Step {
    let c = s[i];
    let a = byte(s, i + 1);
    let b = byte(s, i + 2);
    // a class or comment that never closes ends the reading
    let open_ended = Step { broken: true, ..silent(s.len() as int) };
    if c == b'\\' {
        if i + 2 > s.len() {
            // "the pattern ends with a lone `\`"
            Step { broken: true, ..silent(i + 1) }
        } else if s[i + 1] == b'Q' {
            silent(quote_stop(s, i + 2))
        } else {
            // "a backreference (`\1` to `\9`, `\k<`)"
            Step { unusual: b'1' <= a <= b'9' || (a == b'k' && b == b'<'), ..silent(i + 2) }
        }
    } else if c == b'[' {
        match class_end(s, i, js) {
            Some(e) => silent(e),
            None => open_ended,
        }
    } else if c == b'(' {
        if a == b'?' && b == b'#' {
            match comment_end(s, i + 3) {
                Some(e) => silent(e),
                None => open_ended,
            }
        } else if a == b'?' {
            // "lookaround (`(?=`, `(?!`, `(?<=`, `(?<!`)" and "an atomic group (`(?>`)"
            Step {
                open: true,
                unusual: b == b'=' || b == b'!' || b == b'>' || (b == b'<' && (byte(s, i + 3)
                    == b'=' || byte(s, i + 3) == b'!')),
                free: flags_free(s, i + 2, false, false),
                ..silent(i + 2)
            }
        } else {
            Step { open: true, ..silent(i + 1) }
        }
    } else if c == b')' {
        Step { close: true, ..silent(i + 1) }
    } else if c == b'*' || c == b'+' || c == b'?' {
        // "`*`, `+` or `?` stands at the start of the pattern or right after `|`" is
        // broken; "a possessive quantifier (`*+`, `++`, `?+`)" is unusual
        Step {
            broken: first,
            unusual: a == b'+',
            ..silent(
                if a == b'+' {
                    i + 2
                } else {
                    i + 1
                },
            )
        }
    } else {
        Step { bar: c == b'|', ..silent(i + 1) }
    }
}

} // verus!
