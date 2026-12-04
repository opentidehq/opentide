//! The tokens of a rule's `message` (#1919): Markdown text with Datadog's template variables
//! (`{{severity}}`, `{{@usr.id}}`, `{{service.name}}`), conditionals (`{{#is_match "x" "y"}}` ...
//! `{{/is_match}}`) and helpers (`{{eval "..."}}`). A message is not a query language, so it has
//! no parser, only this lexer, whose vocabulary is the template-variable catalogue
//! (`data/catalogs/datadog/template_variables.toml`, [`crate::catalog::template_variables`]).
//!
//! The lexer reads what is between the braces of each tag and nothing else: the text around the
//! tags is the host's. It never fails: an unterminated tag is read to the end of its line, and a
//! conditional or helper by its form that the catalogue does not list (`{{#is_mtach}}`) is
//! [`TemplateClass::Unknown`], which the editor leaves uncoloured and `opentide lint` warns about.
//! The catalogue holds what the security and the monitors notification pages document (the
//! template language is one). Not tags: a backslash-escaped `\{{` (rendered as written), the
//! text of a raw block (`{{{{raw}}}}` ... `{{{{/raw}}}}`). A triple-brace `{{{x}}}` is a variable
//! rendered unescaped, and `{{!-- ... --}}` is a comment.
//!
//! Proved with Verus (#2645, `.agents/skills/verus/SKILL.md`): for every text, [`tokens`] ends,
//! and its tokens are sorted, disjoint, non-empty and start and end on char boundaries inside
//! the text; a brace token that opens a tag starts at a `{{` after an even run of backslashes,
//! so an odd run (`\{{`) opens none. The catalogue lookups are uninterpreted: the proof holds
//! whatever they answer. A normal build erases the specs and proofs.

use crate::catalog::template_variables;
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within,
    lemma_sorted_disjoint_from_neighbours, sorted_disjoint,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq, valid_utf8,
};

// The bytes `find_byte` has read on this thread: a test bounds the line-end searches of a long
// line of tags (#2645).
#[cfg(test)]
thread_local! {
    static READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// One more byte read by `find_byte` (test builds only).
#[cfg(test)]
fn note_read() {
    READ.with(|read| read.set(read.get().saturating_add(1)));
}

verus! {

/// `c.is_alphanumeric()` (Unicode's Alphabetic and Numeric): uninterpreted, the proofs hold for
/// whatever it answers. Trusted: docs/internal/proofs.md.
#[verifier::external_body]
fn is_alphanumeric(c: char) -> bool {
    c.is_alphanumeric()
}

/// What a token of a message is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateClass {
    /// `{{`, `}}`, `{{{{`, `}}}}`.
    Brace,
    /// A variable: `severity`, the tag key of `{{service.name}}`.
    Variable,
    /// An attribute path (`@usr.id`), or what follows a variable's dot (`.name`).
    Property,
    /// A conditional, with its sigil: `#is_match`, `^if`, `/is_match`.
    Keyword,
    /// A helper: `eval`, `local_time`, `urlencode`.
    Function,
    /// A quoted argument.
    String,
    /// A word that is a conditional or a helper by its form, which the catalogue does not list:
    /// a sigiled word (`#is_mtach`), or a first word with quoted arguments (`evl "x"`). It
    /// gets no colour, and `opentide lint` warns about it (`datadog_message_template`).
    Unknown,
    /// A comment, `{{!-- ... --}}`.
    Comment,
    /// A number argument.
    Number,
}

/// A token's byte range in the message, and what it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TemplateToken {
    /// The first byte.
    pub start: usize,
    /// The byte after the last one.
    pub end: usize,
    /// What it is.
    pub class: TemplateClass,
}

/// Whether the catalogue lists the conditional `text[from..to]` (`is_match`, or `else`). `#`
/// opens it, `^` negates it and `/` closes it, whichever the page writes: Datadog's engine
/// negates any conditional with `^`, though a page lists `#is_priority` alone.
///
/// A catalogue lookup, uninterpreted in the proof of [`tokens`]: only its answer picks a class.
#[verifier::external_body]
fn is_conditional(text: &str, from: usize, to: usize) -> bool {
    text.get(from..to).is_some_and(|word| {
        template_variables().iter().any(|row| {
            row.kind == "conditional"
                && (row.name == word
                    || row.name.strip_prefix(['#', '^']).is_some_and(|n| n == word))
        })
    })
}

/// Whether the catalogue lists the helper `text[from..to]`; uninterpreted, as
/// `is_conditional`.
#[verifier::external_body]
fn is_helper(text: &str, from: usize, to: usize) -> bool {
    text.get(from..to).is_some_and(|word| {
        template_variables()
            .iter()
            .any(|row| row.kind == "helper" && row.name == word)
    })
}

/// The run of backslashes that ends at byte `i` of `bytes`.
pub open spec fn backslashes(bytes: Seq<u8>, i: int) -> nat
    decreases i,
{
    if i <= 0 || i > bytes.len() || bytes[i - 1] != 92u8 {
        0
    } else {
        1 + backslashes(bytes, i - 1)
    }
}

/// Byte `i` of `bytes` may open a tag: a `{{` after an even run of backslashes. After an odd
/// run the braces are escaped (`\{{x}}` renders as written).
pub open spec fn opens_tag(bytes: Seq<u8>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 1 < bytes.len()
    &&& bytes[i] == 123u8
    &&& bytes[i + 1] == 123u8
    &&& backslashes(bytes, i) % 2 == 0
}

/// Token `t` of `bytes` is non-empty, inside the text, and starts and ends on char boundaries;
/// a brace token on a `{` opens a tag.
pub open spec fn in_text(t: TemplateToken, bytes: Seq<u8>) -> bool {
    &&& t.start < t.end <= bytes.len()
    &&& is_char_boundary(bytes, t.start as int)
    &&& is_char_boundary(bytes, t.end as int)
    &&& (t.class is Brace && bytes[t.start as int] == 123u8) ==> opens_tag(bytes, t.start as int)
}

/// The tokens' byte ranges.
pub open spec fn spans(tokens: Seq<TemplateToken>) -> Seq<(nat, nat)> {
    tokens.map_values(|t: TemplateToken| (t.start as nat, t.end as nat))
}

/// Every token is in the text, each ends where the next may start, and none ends past `at`.
pub open spec fn lexed(tokens: Seq<TemplateToken>, bytes: Seq<u8>, at: int) -> bool {
    &&& forall|k: int| 0 <= k < tokens.len() ==> in_text(#[trigger] tokens[k], bytes)
    &&& forall|k: int| 0 <= k < tokens.len() - 1 ==> #[trigger] tokens[k].end <= tokens[k + 1].start
    &&& tokens.len() > 0 ==> tokens.last().end <= at
}

/// Appends the token `start..end` when it is not empty.
fn push(
    out: &mut Vec<TemplateToken>,
    start: usize,
    end: usize,
    class: TemplateClass,
    Ghost(bytes): Ghost<Seq<u8>>,
)
    requires
        lexed(old(out)@, bytes, start as int),
        start <= end,
        start < end ==> in_text(TemplateToken { start, end, class }, bytes),
    ensures
        lexed(final(out)@, bytes, end as int),
{
    if start < end {
        let ghost before = out@;
        out.push(TemplateToken { start, end, class });
        proof {
            assert forall|k: int| 0 <= k < out@.len() implies in_text(#[trigger] out@[k], bytes) by {
                if k < before.len() {
                    assert(out@[k] == before[k]);
                }
            }
            assert forall|k: int| 0 <= k < out@.len() - 1 implies #[trigger] out@[k].end
                <= out@[k + 1].start by {
                assert(out@[k] == before[k]);
                if k + 1 < before.len() {
                    assert(out@[k + 1] == before[k + 1]);
                }
            }
        };
    }
}

/// How many bytes the character whose lead byte is `lead` takes.
fn width(lead: u8) -> (w: usize)
    ensures
        w == lead_width(lead),
{
    if lead < 0x80 {
        1
    } else if lead < 0xe0 {
        2
    } else if lead < 0xf0 {
        3
    } else {
        4
    }
}

/// The first `{{` at or after `from`.
fn find_open(bytes: &[u8], from: usize) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> from <= i && i + 1 < bytes@.len() && bytes@[i as int] == 123u8
            && bytes@[i + 1] == 123u8,
{
    let mut i = from;
    while i < bytes.len() && bytes.len() - i >= 2
        invariant
            from <= i,
        decreases bytes@.len() - i,
    {
        if bytes[i] == b'{' && bytes[i + 1] == b'{' {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first `{{{{/` at or after `from`.
fn find_raw_close(bytes: &[u8], from: usize) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> from <= i && i + 5 <= bytes@.len() && bytes@[i as int] == 123u8,
{
    let mut i = from;
    while i < bytes.len() && bytes.len() - i >= 5
        invariant
            from <= i,
        decreases bytes@.len() - i,
    {
        if bytes[i] == b'{' && bytes[i + 1] == b'{' && bytes[i + 2] == b'{' && bytes[i + 3] == b'{'
            && bytes[i + 4] == b'/' {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first `byte` in `from..to`.
fn find_byte(bytes: &[u8], from: usize, to: usize, byte: u8) -> (r: Option<usize>)
    requires
        to <= bytes@.len(),
    ensures
        r matches Some(i) ==> from <= i < to && bytes@[i as int] == byte,
{
    let mut i = from;
    while i < to
        invariant
            from <= i,
            to <= bytes@.len(),
        decreases to - i,
    {
        #[cfg(test)]
        note_read();
        if bytes[i] == byte {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first run of `width` closing braces inside `from..to`.
fn find_close(bytes: &[u8], from: usize, to: usize, width: usize) -> (r: Option<usize>)
    requires
        to <= bytes@.len(),
        1 <= width,
    ensures
        r matches Some(i) ==> from <= i && i + width <= to && forall|k: int|
            i <= k < i + width ==> bytes@[k] == 125u8,
{
    let mut i = from;
    while i < to && to - i >= width
        invariant
            from <= i,
            to <= bytes@.len(),
            1 <= width,
        decreases to - i,
    {
        let mut k = 0;
        while k < width && bytes[i + k] == b'}'
            invariant
                0 <= k <= width,
                i + width <= to <= bytes@.len(),
                forall|m: int| i <= m < i + k ==> bytes@[m] == 125u8,
            decreases width - k,
        {
            k += 1;
        }
        if k == width {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The run of backslashes that ends at byte `open`.
fn backslash_run(bytes: &[u8], open: usize) -> (r: usize)
    requires
        open <= bytes@.len(),
    ensures
        r == backslashes(bytes@, open as int),
{
    let mut i = open;
    while i > 0 && bytes[i - 1] == b'\\'
        invariant
            i <= open <= bytes@.len(),
            backslashes(bytes@, open as int) == (open - i) + backslashes(bytes@, i as int),
        decreases i,
    {
        i -= 1;
    }
    open - i
}

/// Where the character at char boundary `at` ends.
fn char_end(bytes: &[u8], at: usize, Ghost(to): Ghost<int>) -> (r: usize)
    requires
        valid_utf8(bytes@),
        at < to <= bytes@.len(),
        is_char_boundary(bytes@, at as int),
        is_char_boundary(bytes@, to),
    ensures
        at < r <= to,
        r == at + lead_width(bytes@[at as int]),
        is_char_boundary(bytes@, r as int),
{
    proof {
        lemma_char_end(bytes@, at as int);
        lemma_char_within(bytes@, at as int, to);
    }
    at + width(bytes[at])
}

/// Whether the character at char boundary `at` is white space.
#[expect(clippy::string_slice, reason = "`at` is a char boundary: the precondition")]
fn is_space(text: &str, at: usize) -> bool
    requires
        at <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), at as int),
{
    proof {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    match text[at..].chars().next() {
        Some(c) => c.is_whitespace(),
        None => false,
    }
}

/// Whether the character at char boundary `at` continues a word: variable and attribute
/// characters.
#[expect(clippy::string_slice, reason = "`at` is a char boundary: the precondition")]
fn is_word(text: &str, at: usize) -> bool
    requires
        at <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), at as int),
{
    proof {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    match text[at..].chars().next() {
        Some(c) => is_alphanumeric(c) || c == '_' || c == '.' || c == '-' || c == '@' || c == '#'
            || c == '^' || c == '/',
        None => false,
    }
}

/// `from` past the white space of `from..to`.
fn skip_space(text: &str, from: usize, to: usize) -> (r: usize)
    requires
        from <= to <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
    ensures
        from <= r <= to,
        is_char_boundary(text.spec_bytes(), r as int),
{
    let bytes = text.as_bytes();
    proof {
        encode_utf8_valid_utf8(text@);
    }
    let mut k = from;
    while k < to && is_space(text, k)
        invariant
            bytes@ == text.spec_bytes(),
            valid_utf8(bytes@),
            from <= k <= to <= bytes@.len(),
            is_char_boundary(bytes@, k as int),
            is_char_boundary(bytes@, to as int),
        decreases to - k,
    {
        k = char_end(bytes, k, Ghost(to as int));
    }
    k
}

/// The end of the word that starts at `from`, inside `from..to`: variable and attribute
/// characters.
fn word_end(text: &str, from: usize, to: usize) -> (r: usize)
    requires
        from <= to <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
    ensures
        from <= r <= to,
        is_char_boundary(text.spec_bytes(), r as int),
{
    let bytes = text.as_bytes();
    proof {
        encode_utf8_valid_utf8(text@);
    }
    let mut k = from;
    while k < to && is_word(text, k)
        invariant
            bytes@ == text.spec_bytes(),
            valid_utf8(bytes@),
            from <= k <= to <= bytes@.len(),
            is_char_boundary(bytes@, k as int),
            is_char_boundary(bytes@, to as int),
        decreases to - k,
    {
        k = char_end(bytes, k, Ghost(to as int));
    }
    k
}

/// The end of the string quoted with `quote` (`"` or `'`) at `at`, inside `at..to`, quotes
/// included; an unclosed one runs to `to`. A backslash escapes the next character.
fn string_end(bytes: &[u8], at: usize, to: usize, quote: u8) -> (r: usize)
    requires
        valid_utf8(bytes@),
        at < to <= bytes@.len(),
        bytes@[at as int] < 0x80u8,
        quote < 0x80u8,
        is_char_boundary(bytes@, at as int),
        is_char_boundary(bytes@, to as int),
    ensures
        at < r <= to,
        is_char_boundary(bytes@, r as int),
{
    proof {
        lemma_ascii_char(bytes@, at as int);
    }
    let mut j = at + 1;
    while j < to
        invariant
            valid_utf8(bytes@),
            quote < 0x80u8,
            at < j <= to <= bytes@.len(),
            is_char_boundary(bytes@, j as int),
            is_char_boundary(bytes@, to as int),
        decreases to - j,
    {
        let b = bytes[j];
        if b == b'\\' {
            proof {
                lemma_ascii_char(bytes@, j as int);
            }
            j += 1;
            if j < to {
                j = char_end(bytes, j, Ghost(to as int));
            }
        } else if b == quote {
            proof {
                lemma_ascii_char(bytes@, j as int);
            }
            return j + 1;
        } else {
            j = char_end(bytes, j, Ghost(to as int));
        }
    }
    to
}

/// Whether a `"` follows `from` in `from..to`, past white space.
fn quoted_follows(text: &str, from: usize, to: usize) -> bool
    requires
        from <= to <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
{
    let next = skip_space(text, from, to);
    next < to && text.as_bytes()[next] == b'"'
}

/// Whether `b` is an ASCII digit.
#[expect(clippy::manual_is_ascii_check, reason = "Verus specifies no `u8::is_ascii_digit`")]
fn is_digit(b: u8) -> bool {
    matches!(b, b'0'..=b'9')
}

/// Whether `bytes[from..to]` is digits and dots.
fn is_number(bytes: &[u8], from: usize, to: usize) -> bool
    requires
        to <= bytes@.len(),
{
    let mut k = from;
    while k < to
        invariant
            to <= bytes@.len(),
        decreases to - k,
    {
        if !matches!(bytes[k], b'0'..=b'9' | b'.') {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether `bytes[from..to]` is `else`.
fn is_else(bytes: &[u8], from: usize, to: usize) -> bool
    requires
        from <= to <= bytes@.len(),
{
    to - from == 4 && bytes[from] == b'e' && bytes[from + 1] == b'l' && bytes[from + 2] == b's'
        && bytes[from + 3] == b'e'
}

/// The tokens of `text`, in order.
///
/// Proved (#2645): the scan ends on any text; the tokens are sorted, disjoint, non-empty, and
/// start and end on char boundaries inside the text; a brace token that opens a tag starts at
/// a `{{` after an even run of backslashes, so `\{{` opens no tag.
#[must_use]
#[expect(
    clippy::too_many_lines,
    clippy::collapsible_if,
    reason = "the loop invariant is the proof (#2645); Verus reads no `if let` chain"
)]
pub fn tokens(text: &str) -> (out: Vec<TemplateToken>)
    ensures
        forall|k: int| 0 <= k < out@.len() ==> in_text(#[trigger] out@[k], text.spec_bytes()),
        sorted_disjoint(spans(out@)),
{
    let bytes = text.as_bytes();
    let ghost b = bytes@;
    proof {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(b);
    }
    let len = bytes.len();
    let mut out = Vec::new();
    let mut at = 0;
    // A line break, or the end, found for an earlier tag (`searched`).
    let mut newline = len;
    let mut searched = false;
    while let Some(open) = find_open(bytes, at)
        invariant
            b == bytes@,
            b == text.spec_bytes(),
            len == b.len(),
            newline <= len,
            newline < len ==> b[newline as int] == 0x0Au8,
            valid_utf8(b),
            at <= b.len(),
            is_char_boundary(b, at as int),
            is_char_boundary(b, b.len() as int),
            lexed(out@, b, at as int),
        decreases b.len() - at,
    {
        proof {
            lemma_ascii_char(b, open as int);
            lemma_ascii_char(b, open + 1);
        }
        // `\{{x}}` renders as written: an odd run of backslashes escapes the braces.
        if backslash_run(bytes, open) % 2 == 1 {
            at = open + 2;
            continue;
        }
        // `{{{{` opens a raw tag, `{{{` an unescaped variable; any other run is a tag whose first
        // two braces are the open.
        let mut width = 2;
        while width < 4 && open + width < len && bytes[open + width] == b'{'
            invariant
                len == b.len(),
                2 <= width <= 4,
                open + width <= b.len(),
                bytes@ == b,
                valid_utf8(b),
                is_char_boundary(b, (open + width) as int),
            decreases 4 - width,
        {
            proof {
                lemma_ascii_char(b, (open + width) as int);
            }
            width += 1;
        }
        let raw = width == 4;
        let body_start = open + width;
        // The first line break at or after `body_start`: the one found for an earlier tag, if
        // it is not behind, as no line break lies between that tag and it (one search per
        // line, not per tag: a long line of tags was quadratic).
        if !(searched && body_start <= newline) {
            newline = match find_byte(bytes, body_start, bytes.len(), b'\n') {
                Some(n) => n,
                None => bytes.len(),
            };
            searched = true;
        }
        let line_end = newline;
        proof {
            if line_end < b.len() {
                lemma_ascii_char(b, line_end as int);
            }
        }
        let (body_end, closed) = match find_close(bytes, body_start, line_end, width) {
            Some(n) => (n, true),
            None => (line_end, false),
        };
        proof {
            if closed {
                lemma_ascii_char(b, body_end as int);
                assert(b[body_end as int] == 125u8);
                lemma_ascii_char(b, (body_end + width - 1) as int);
            }
        }
        push(&mut out, open, body_start, TemplateClass::Brace, Ghost(b));
        if body_start < body_end && bytes[body_start] == b'!' {
            push(&mut out, body_start, body_end, TemplateClass::Comment, Ghost(b));
        } else {
            tag_body(text, body_start, body_end, raw, &mut out);
        }
        at = body_end;
        if closed {
            push(&mut out, body_end, body_end + width, TemplateClass::Brace, Ghost(b));
            at = body_end + width;
        }
        if raw && closed {
            // The text up to the matching `{{{{/` is not a template.
            let first = skip_space(text, body_start, body_end);
            let is_closing = first < body_end && bytes[first] == b'/';
            if !is_closing {
                if let Some(n) = find_raw_close(bytes, at) {
                    proof {
                        lemma_ascii_char(b, n as int);
                    }
                    at = n;
                }
            }
        }
    }
    proof {
        let s = spans(out@);
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k].0 <= s[k].1 by {
            assert(in_text(out@[k], b));
        }
        assert forall|k: int| 0 <= k < s.len() - 1 implies #[trigger] s[k].1 <= s[k + 1].0 by {
            assert(out@[k].end <= out@[k + 1].start);
        }
        lemma_sorted_disjoint_from_neighbours(s);
    }
    out
}

/// The tokens of the tag body `text[start..end]`.
#[expect(clippy::too_many_lines, reason = "the classes in the order the lexer tries them")]
fn tag_body(text: &str, start: usize, end: usize, raw: bool, out: &mut Vec<TemplateToken>)
    requires
        start <= end <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
        is_char_boundary(text.spec_bytes(), end as int),
        lexed(old(out)@, text.spec_bytes(), start as int),
    ensures
        lexed(final(out)@, text.spec_bytes(), end as int),
{
    let bytes = text.as_bytes();
    let ghost b = bytes@;
    proof {
        encode_utf8_valid_utf8(text@);
    }
    let mut at = start;
    let mut first = true;
    while at < end
        invariant
            b == bytes@,
            b == text.spec_bytes(),
            valid_utf8(b),
            start <= at <= end <= b.len(),
            is_char_boundary(b, at as int),
            is_char_boundary(b, end as int),
            lexed(out@, b, at as int),
        decreases end - at,
    {
        let lead = bytes[at];
        if is_space(text, at) {
            at = char_end(bytes, at, Ghost(end as int));
            continue;
        }
        let quoted = lead == b'"' || lead == b'\'';
        let stop = if quoted {
            string_end(bytes, at, end, lead)
        } else if lead == b'[' {
            proof {
                lemma_ascii_char(b, at as int);
            }
            let close = match find_byte(bytes, at, end, b']') {
                Some(n) => {
                    proof {
                        lemma_ascii_char(b, n as int);
                    }
                    n + 1
                },
                None => end,
            };
            word_end(text, close, end)
        } else {
            let next = char_end(bytes, at, Ghost(end as int));
            let word = word_end(text, at, end);
            if word < next {
                next
            } else {
                word
            }
        };
        proof {
            if lead < 0x80 {
                lemma_ascii_char(b, at as int);
            }
        }
        if quoted {
            push(out, at, stop, TemplateClass::String, Ghost(b));
        } else if lead == b'@' {
            push(out, at, stop, TemplateClass::Property, Ghost(b));
        } else if (lead == b'#' || lead == b'^' || lead == b'/') && first {
            if is_conditional(text, at + 1, stop) {
                push(out, at, stop, TemplateClass::Keyword, Ghost(b));
            } else if lead == b'/' && is_helper(text, at + 1, stop) {
                // `{{{{/raw}}}}`.
                push(out, at, stop, TemplateClass::Function, Ghost(b));
            } else {
                push(out, at, stop, TemplateClass::Unknown, Ghost(b));
            }
        } else if is_digit(lead) && is_number(bytes, at, stop) {
            push(out, at, stop, TemplateClass::Number, Ghost(b));
        } else if first && is_helper(text, at, stop) {
            push(out, at, stop, TemplateClass::Function, Ghost(b));
        } else if first && (raw || is_else(bytes, at, stop)) && is_conditional(text, at, stop) {
            // A raw tag names its conditional without the sigil: `{{{{is_match "a" "b"}}}}`.
            push(out, at, stop, TemplateClass::Keyword, Ghost(b));
        } else if first && quoted_follows(text, stop, end) {
            // A word with quoted arguments is a helper or a conditional, never a variable.
            push(out, at, stop, TemplateClass::Unknown, Ghost(b));
        } else {
            // `service.name`, `[dot.key].name`: the key is the variable, the rest its property.
            let split = if lead == b'[' {
                match find_byte(bytes, at, stop, b']') {
                    Some(n) => {
                        proof {
                            lemma_ascii_char(b, n as int);
                        }
                        n + 1
                    },
                    None => stop,
                }
            } else {
                match find_byte(bytes, at, stop, b'.') {
                    Some(n) => {
                        proof {
                            lemma_ascii_char(b, n as int);
                        }
                        n
                    },
                    None => stop,
                }
            };
            push(out, at, split, TemplateClass::Variable, Ghost(b));
            push(out, split, stop, TemplateClass::Property, Ghost(b));
        }
        first = false;
        at = stop;
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use TemplateClass::*;

    fn lexed(text: &str) -> Vec<(&str, TemplateClass)> {
        tokens(text)
            .into_iter()
            .map(|t| (text.get(t.start..t.end).unwrap_or(""), t.class))
            .collect()
    }

    #[test]
    fn variables_attributes_and_tags() {
        assert_eq!(
            lexed("{{severity}} {{@usr.id}} {{service.name}} {{[dot.key].name}}"),
            [
                ("{{", Brace),
                ("severity", Variable),
                ("}}", Brace),
                ("{{", Brace),
                ("@usr.id", Property),
                ("}}", Brace),
                ("{{", Brace),
                ("service", Variable),
                (".name", Property),
                ("}}", Brace),
                ("{{", Brace),
                ("[dot.key]", Variable),
                (".name", Property),
                ("}}", Brace),
            ]
        );
        // A variable with a query name under it.
        assert_eq!(
            lexed("{{events_matched_per_query.failed}}")[1..3],
            [
                ("events_matched_per_query", Variable),
                (".failed", Property)
            ]
        );
    }

    #[test]
    fn conditionals_and_helpers() {
        assert_eq!(
            lexed(
                r#"{{#is_match "@a" "x\"y"}}hi{{/is_match}}{{#if @b}}{{eval "first_seen_epoch-1"}}{{urlencode "service.name"}}{{local_time "last_seen" "Asia/Tokyo"}}"#
            ),
            [
                ("{{", Brace),
                ("#is_match", Keyword),
                ("\"@a\"", String),
                (r#""x\"y""#, String),
                ("}}", Brace),
                ("{{", Brace),
                ("/is_match", Keyword),
                ("}}", Brace),
                ("{{", Brace),
                ("#if", Keyword),
                ("@b", Property),
                ("}}", Brace),
                ("{{", Brace),
                ("eval", Function),
                ("\"first_seen_epoch-1\"", String),
                ("}}", Brace),
                ("{{", Brace),
                ("urlencode", Function),
                ("\"service.name\"", String),
                ("}}", Brace),
                ("{{", Brace),
                ("local_time", Function),
                ("\"last_seen\"", String),
                ("\"Asia/Tokyo\"", String),
                ("}}", Brace),
            ]
        );
    }

    #[test]
    fn a_conditional_or_helper_the_catalogue_does_not_list_is_unknown() {
        assert_eq!(
            lexed("{{#is_mtach \"a\" \"b\"}}"),
            [
                ("{{", Brace),
                ("#is_mtach", Unknown),
                ("\"a\"", String),
                ("\"b\"", String),
                ("}}", Brace)
            ]
        );
        // `/` closes what `#` or `^` opened; `{{/nonsense}}` and a helper's typo are unknown.
        assert!(
            lexed("{{/is_exact_match}}")
                .iter()
                .any(|(t, c)| *t == "/is_exact_match" && *c == Keyword)
        );
        assert!(lexed("{{/nonsense}}").contains(&("/nonsense", Unknown)));
        assert!(lexed("{{evl \"1+1\"}}").contains(&("evl", Unknown)));
        assert!(lexed("{{^is_match \"a\" \"b\"}}").contains(&("^is_match", Keyword)));
        // A tag variable is never unknown: a bare word, a dotted key, a bracketed key.
        for tag in [
            "{{env}}",
            "{{TeamName}}",
            "{{service.name}}",
            "{{[a.b].name}}",
            "{{ item }}",
        ] {
            assert!(!lexed(tag).iter().any(|(_, c)| *c == Unknown), "{tag}");
        }
        // A raw tag names its conditional bare, as the docs write it.
        let raw = lexed("{{{{is_match \"host.name\" \"<HOST>\"}}}}x{{{{/is_match}}}}");
        assert!(raw.contains(&("is_match", Keyword)), "{raw:?}");
        assert!(!raw.iter().any(|(_, c)| *c == Unknown), "{raw:?}");
    }

    /// Every conditional the two notification pages list (the security rule page's table and the
    /// monitors page's), with the helpers and `else`: none is unknown, whichever sigil opens it.
    #[test]
    fn every_documented_conditional_is_known() {
        let documented = [
            "is_match",
            "is_exact_match",
            "if",
            "is_alert",
            "is_warning",
            "is_recovery",
            "is_warning_recovery",
            "is_alert_recovery",
            "is_alert_to_warning",
            "is_no_data",
            "is_no_data_recovery",
            "is_priority",
            "is_unknown",
            "is_renotify",
        ];
        for name in documented {
            for sigil in ['#', '^'] {
                let text = format!("{{{{{sigil}{name} 'P1' \"x\"}}}}t{{{{/{name}}}}}");
                let found = lexed(&text);
                assert!(
                    found
                        .iter()
                        .any(|(t, c)| t.get(1..) == Some(name) && *c == Keyword),
                    "{text}: {found:?}"
                );
                assert!(
                    !found.iter().any(|(_, c)| *c == Unknown),
                    "{text}: {found:?}"
                );
            }
        }
        let found = lexed("{{#is_alert}}a{{else}}b{{/is_alert}}");
        assert!(found.contains(&("else", Keyword)), "{found:?}");
        // Single-quoted arguments, as `{{#is_priority 'P1'}}` writes them.
        assert!(lexed("{{#is_priority 'P1'}}").contains(&("'P1'", String)));
        // The catalogue names each of them, from the page that documents it.
        for name in documented {
            assert!(
                template_variables()
                    .iter()
                    .any(|row| row.kind == "conditional"
                        && row.name.trim_start_matches(['#', '^']) == name
                        && !row.pages.is_empty()),
                "{name}"
            );
        }
        for helper in ["eval", "local_time", "urlencode", "raw"] {
            assert!(
                !lexed(&format!("{{{{{helper} \"x\"}}}}"))
                    .iter()
                    .any(|(_, c)| *c == Unknown)
            );
        }
    }

    #[test]
    fn escaped_braces_triple_braces_and_comments() {
        // A backslash escapes the braces: written as is, no tag, no unknown word.
        assert!(tokens("\\{{#is_mtach \"a\"}} and \\{{severity}}").is_empty());
        // Two backslashes are a backslash and a tag.
        assert!(lexed("\\\\{{severity}}").contains(&("severity", Variable)));
        // An escaped tag does not hide the next one.
        assert!(lexed("\\{{x}} {{severity}}").contains(&("severity", Variable)));
        // `{{{x}}}` is a variable; `{{!-- c --}}` a comment, whatever it holds.
        assert_eq!(
            lexed("{{{check_message}}}"),
            [("{{{", Brace), ("check_message", Variable), ("}}}", Brace)]
        );
        assert_eq!(
            lexed("{{!-- {{#is_mtach \"a\"}} --}}"),
            [
                ("{{", Brace),
                ("!-- {{#is_mtach \"a\"", Comment),
                ("}}", Brace)
            ]
        );
    }

    #[test]
    fn raw_blocks_and_unterminated_tags() {
        // The text of a raw block is not read; its tags are.
        assert_eq!(
            lexed("{{{{raw}}}}{{ .x }}{{{{/raw}}}}"),
            [
                ("{{{{", Brace),
                ("raw", Function),
                ("}}}}", Brace),
                ("{{{{", Brace),
                ("/raw", Function),
                ("}}}}", Brace),
            ]
        );
        // An unterminated tag runs to the end of its line; the next line is text.
        assert_eq!(
            lexed("a {{severity\n{{rule_name}}"),
            [
                ("{{", Brace),
                ("severity", Variable),
                ("{{", Brace),
                ("rule_name", Variable),
                ("}}", Brace),
            ]
        );
        assert!(tokens("plain text, no tags").is_empty());
        assert!(tokens("").is_empty());
    }

    #[test]
    fn numbers_and_non_ascii_text_are_safe() {
        assert!(
            lexed("{{#is_match \"é\" 3}}é{{/is_match}} ünï {{x}}")
                .iter()
                .any(|(t, c)| *t == "3" && *c == Number)
        );
        let _ = tokens("{{{ {{[ {{\"unclosed");
        let _ = tokens("{{@}} {{#}} {{[}} {{é}}");
    }

    // `tokens` and its helpers as they were before their kernel moved onto bytes for the proof.
    /// [`tokens`] as it was before the proof (#2645): its kernel moved onto bytes, and the two
    /// must agree.
    fn tokens_as_before(text: &str) -> Vec<TemplateToken> {
        let mut out = Vec::new();
        let mut at = 0;
        while let Some(found) = text.get(at..).and_then(|rest| rest.find("{{")) {
            let open = at + found;
            // `\{{x}}` renders as written: an odd run of backslashes escapes the braces.
            let slashes = text.get(..open).map_or(0, |head| {
                head.bytes().rev().take_while(|b| *b == b'\\').count()
            });
            if slashes % 2 == 1 {
                at = open + 2;
                continue;
            }
            let braces = text
                .get(open..)
                .map_or(0, |rest| rest.bytes().take_while(|b| *b == b'{').count());
            // `{{{{` opens a raw tag, `{{{` an unescaped variable; any other run is a tag whose first
            // two braces are the open.
            let raw = braces >= 4;
            let width = match braces {
                0..=2 => 2,
                3 => 3,
                _ => 4,
            };
            let close = if width == 2 {
                "}}"
            } else if width == 3 {
                "}}}"
            } else {
                "}}}}"
            };
            let body_start = open + width;
            let line_end = text
                .get(body_start..)
                .and_then(|rest| rest.find('\n'))
                .map_or(text.len(), |n| body_start + n);
            let (body_end, closed) = match text
                .get(body_start..line_end)
                .and_then(|line| line.find(close))
            {
                Some(n) => (body_start + n, true),
                None => (line_end, false),
            };
            out.push(TemplateToken {
                start: open,
                end: body_start,
                class: TemplateClass::Brace,
            });
            if text
                .get(body_start..body_end)
                .is_some_and(|b| b.starts_with('!'))
            {
                out.push(TemplateToken {
                    start: body_start,
                    end: body_end,
                    class: TemplateClass::Comment,
                });
            } else {
                tag_body_as_before(text, body_start, body_end, raw, &mut out);
            }
            at = body_end;
            if closed {
                out.push(TemplateToken {
                    start: body_end,
                    end: body_end + width,
                    class: TemplateClass::Brace,
                });
                at = body_end + width;
            }
            if raw && closed {
                // The text up to the matching `{{{{/` is not a template.
                let is_closing = text
                    .get(body_start..body_end)
                    .is_some_and(|b| b.trim_start().starts_with('/'));
                if !is_closing && let Some(n) = text.get(at..).and_then(|rest| rest.find("{{{{/")) {
                    at += n;
                }
            }
        }
        out
    }

    /// The tokens of the tag body `text[start..end]`.
    fn tag_body_as_before(
        text: &str,
        start: usize,
        end: usize,
        raw: bool,
        out: &mut Vec<TemplateToken>,
    ) {
        let Some(body) = text.get(start..end) else {
            return;
        };
        let mut push = |from: usize, to: usize, class| {
            if from < to {
                out.push(TemplateToken {
                    start: start + from,
                    end: start + to,
                    class,
                });
            }
        };
        let mut at = 0;
        let mut first = true;
        while let Some(rest) = body.get(at..) {
            let Some(ch) = rest.chars().next() else {
                break;
            };
            if ch.is_whitespace() {
                at += ch.len_utf8();
                continue;
            }
            let len = match ch {
                '"' | '\'' => string_len_as_before(rest, ch),
                '[' => {
                    let close = rest.find(']').map_or(rest.len(), |n| n + 1);
                    close + rest.get(close..).map_or(0, word_len_as_before)
                }
                _ => word_len_as_before(rest).max(ch.len_utf8()),
            };
            let word = rest.get(..len).unwrap_or("");
            match ch {
                '"' | '\'' => push(at, at + len, TemplateClass::String),
                '@' => push(at, at + len, TemplateClass::Property),
                '#' | '^' | '/' if first => {
                    let name = word.get(1..).unwrap_or("");
                    if is_conditional(name, 0, name.len()) {
                        push(at, at + len, TemplateClass::Keyword);
                    } else if ch == '/' && is_helper(name, 0, name.len()) {
                        // `{{{{/raw}}}}`.
                        push(at, at + len, TemplateClass::Function);
                    } else {
                        push(at, at + len, TemplateClass::Unknown);
                    }
                }
                c if c.is_ascii_digit()
                    && word.bytes().all(|b| b.is_ascii_digit() || b == b'.') =>
                {
                    push(at, at + len, TemplateClass::Number);
                }
                _ if first && is_helper(word, 0, word.len()) => {
                    push(at, at + len, TemplateClass::Function);
                }
                // A raw tag names its conditional without the sigil: `{{{{is_match "a" "b"}}}}`.
                _ if first && (raw || word == "else") && is_conditional(word, 0, word.len()) => {
                    push(at, at + len, TemplateClass::Keyword);
                }
                // A word with quoted arguments is a helper or a conditional, never a variable.
                _ if first
                    && body
                        .get(at + len..)
                        .is_some_and(|r| r.trim_start().starts_with('"')) =>
                {
                    push(at, at + len, TemplateClass::Unknown);
                }
                _ => {
                    // `service.name`, `[dot.key].name`: the key is the variable, the rest its property.
                    let split = if ch == '[' {
                        word.find(']').map_or(len, |n| n + 1)
                    } else {
                        word.find('.').unwrap_or(len)
                    };
                    push(at, at + split, TemplateClass::Variable);
                    push(at + split, at + len, TemplateClass::Property);
                }
            }
            first = false;
            at += len;
        }
    }

    /// The length of the word at the start of `text`: variable and attribute characters.
    fn word_len_as_before(text: &str) -> usize {
        text.find(|c: char| {
            !(c.is_alphanumeric() || matches!(c, '_' | '.' | '-' | '@' | '#' | '^' | '/'))
        })
        .unwrap_or(text.len())
    }

    /// The length of the string quoted with `quote` (`"` or `'`) at the start of `text`, quotes
    /// included; an unclosed one is the rest of the text. A backslash escapes the next character.
    fn string_len_as_before(text: &str, quote: char) -> usize {
        let mut chars = text.char_indices().skip(1);
        while let Some((i, c)) = chars.next() {
            match c {
                '\\' => {
                    chars.next();
                }
                c if c == quote => return i + 1,
                _ => {}
            }
        }
        text.len()
    }

    /// Tags on one line share a search for its end: the lexer found the line
    /// end again for every tag, which made a long line of tags quadratic.
    /// The tokens are those of the old lexer, with line breaks between runs
    /// of tags and tags left open.
    #[test]
    fn a_line_of_tags_lexes_as_before() {
        let mut text = std::string::String::new();
        for k in 0..600 {
            text.push_str(match k % 7 {
                0 => "{{a}} ",
                1 => "{{#is_match \"x\" \"y\"}}",
                2 => "\n",
                3 => "{{b",
                4 => "{{{{raw}}}}x{{{{/raw}}}}",
                5 => "\\{{c}}",
                _ => "{{!-- note --}}",
            });
        }
        assert_eq!(tokens(&text), tokens_as_before(&text));
        let line = "{{a}} ".repeat(2_000);
        assert_eq!(tokens(&line), tokens_as_before(&line));
    }

    /// A long line of tags is read in time linear in its length: the line end is searched for
    /// once, not once per tag, which read the rest of the line again for every tag (#2645).
    #[test]
    fn a_line_of_tags_reads_each_byte_a_bounded_number_of_times() {
        for line in [
            "{{a}} ".repeat(2_000),
            "{{#is_match \"x\" \"y\"}}{{b}}".repeat(1_000),
        ] {
            READ.with(|read| read.set(0));
            let _ = tokens(&line);
            let read = READ.with(std::cell::Cell::get);
            assert!(
                read <= 2 * line.len(),
                "the line-end searches read {read} bytes of {}",
                line.len()
            );
        }
    }

    /// The proved kernel reads every message as the code before it did: the same tokens for
    /// generated texts of braces, backslashes, quotes, sigils, digits, white space (Unicode's
    /// too) and multi-byte characters.
    #[test]
    fn the_kernel_lexes_as_before() {
        let alphabet = [
            "{",
            "{{",
            "}",
            "}}",
            "\\",
            "\"",
            "'",
            "!",
            "#",
            "^",
            "/",
            "@",
            "[",
            "]",
            ".",
            "-",
            "_",
            "1",
            "3.5",
            "a",
            "is_match",
            "eval",
            "else",
            "raw",
            " ",
            "\t",
            "\n",
            "\u{a0}",
            "\u{2003}",
            "\u{e9}",
            "\u{1F600}",
            "{{{{/",
            "--",
        ];
        let mut seed: u32 = 7;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as usize
        };
        for _ in 0..20_000 {
            let len = next() % 24;
            let text: std::string::String = (0..len)
                .map(|_| alphabet[next() % alphabet.len()])
                .collect();
            assert_eq!(tokens(&text), tokens_as_before(&text), "{text:?}");
        }
        for text in [
            "{{severity}} {{@usr.id}} {{service.name}} {{[dot.key].name}}",
            "{{{{raw}}}}{{ .x }}{{{{/raw}}}}",
            "\\{{#is_mtach \"a\"}} and \\{{severity}}",
            "{{!-- {{#is_mtach \"a\"}} --}}",
        ] {
            assert_eq!(tokens(text), tokens_as_before(text), "{text:?}");
        }
    }
}
