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
use opentide_parse::_VERUS_VERIFIED_quoted_body;
#[cfg(verus_keep_ghost)]
use opentide_parse::lemma_quoted;
use opentide_parse::{ByteSet, Escape, QuoteRule, quoted_body};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within,
    lemma_sorted_disjoint_from_neighbours, sorted_disjoint,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    decode_first_scalar, encode_utf8, encode_utf8_first_scalar, encode_utf8_valid_utf8,
    is_char_boundary, is_char_boundary_start_end_of_seq, valid_utf8,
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

/// What a token of a message is.
#[verus_verify]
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
#[verus_verify]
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
#[verus_verify(external_body)]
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
#[verus_verify(external_body)]
fn is_helper(text: &str, from: usize, to: usize) -> bool {
    text.get(from..to).is_some_and(|word| {
        template_variables()
            .iter()
            .any(|row| row.kind == "helper" && row.name == word)
    })
}

/// How many bytes the character whose lead byte is `lead` takes.
#[verus_spec(w => ensures w == lead_width(lead))]
fn width(lead: u8) -> usize {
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

/// Whether `b` is an ASCII digit.
#[verus_verify]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "Verus specifies no `u8::is_ascii_digit`"
)]
fn is_digit(b: u8) -> bool {
    matches!(b, b'0'..=b'9')
}

/// Appends the token `start..end` when it is not empty.
#[verus_spec(
    with
        Ghost(bytes): Ghost<Seq<u8>>
    requires
        lexed(old(out)@, bytes, start as int),
        start <= end,
        start < end ==> in_text(TemplateToken { start, end, class }, bytes),
    ensures
        lexed(final(out)@, bytes, end as int),
        braces(final(out)@) == if start < end && class is Brace {
            braces(old(out)@).push((start as int, end as int))
        } else {
            braces(old(out)@)
        },
        forall|k: int|
            held(old(out)@, k) || start <= k < end ==> #[trigger] held(final(out)@, k),
)]
fn push(out: &mut Vec<TemplateToken>, start: usize, end: usize, class: TemplateClass) {
    if start < end {
        proof_decl! { let ghost before = out@; }
        out.push(TemplateToken { start, end, class });
        proof! {
            reveal(braces);
            assert(out@.drop_last() =~= before);
            assert forall|k: int| held(before, k) || start <= k < end implies #[trigger] held(
                out@,
                k,
            ) by {
                if held(before, k) {
                    let j = choose|j: int|
                        0 <= j < before.len() && (#[trigger] before[j]).start <= k < before[j].end;
                    assert(out@[j] == before[j]);
                } else {
                    assert(out@[before.len() as int].start <= k);
                }
            }
            assert forall|k: int| 0 <= k < out@.len() implies in_text(
                #[trigger] out@[k],
                bytes,
            ) by {
                if k < before.len() {
                    assert(out@[k] == before[k]);
                }
            }
            assert forall|k: int| 0 <= k < out@.len() - 1 implies #[trigger] out@[k].end <= out@[k
                + 1].start by {
                assert(out@[k] == before[k]);
                if k + 1 < before.len() {
                    assert(out@[k + 1] == before[k + 1]);
                }
            }
        };
    }
}

/// The first `{{` at or after `from`. Reads two bytes for each position it tries.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        forall|k: int|
            from <= k < (match r {
                Some(i) => i as int,
                None => bytes@.len() as int,
            }) ==> !#[trigger] opens_at(bytes@, k),
        r matches Some(i) ==> from <= i && i + 1 < bytes@.len() && bytes@[i as int] == 123u8
            && bytes@[i + 1] == 123u8,
        final(reads)@ <= old(reads)@ + 2 * (match r {
            Some(i) => i - from,
            None => dist(from as int, bytes@.len() as int),
        }) + 2,
)]
fn find_open(bytes: &[u8], from: usize) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            forall|k: int| from <= k < i ==> !#[trigger] opens_at(bytes@, k),
            i <= bytes@.len() || i == from,
            reads@ <= old(reads)@ + 2 * (i - from),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() && bytes.len() - i >= 2 {
        proof! { *reads = Ghost(reads@ + 2); }
        if bytes[i] == b'{' && bytes[i + 1] == b'{' {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first `{{{{/` at or after `from`; none when no `{{{{/` starts at or after `from`. Reads
/// five bytes for each position it tries.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        r matches Some(i) ==> from <= i && raw_close_at(bytes@, i as int),
        forall|j: int|
            from <= j && (r matches Some(i) ==> j < i) ==> !#[trigger] raw_close_at(bytes@, j),
        final(reads)@ <= old(reads)@ + 5 * (match r {
            Some(i) => i - from,
            None => dist(from as int, bytes@.len() as int),
        }) + 5,
)]
fn find_raw_close(bytes: &[u8], from: usize) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            i <= bytes@.len() || i == from,
            forall|j: int| from <= j < i ==> !raw_close_at(bytes@, j),
            reads@ <= old(reads)@ + 5 * (i - from),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() && bytes.len() - i >= 5 {
        #[cfg(test)]
        note_read();
        proof! { *reads = Ghost(reads@ + 5); }
        if bytes[i] == b'{'
            && bytes[i + 1] == b'{'
            && bytes[i + 2] == b'{'
            && bytes[i + 3] == b'{'
            && bytes[i + 4] == b'/'
        {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first `byte` in `from..to`. Reads one byte for each position it tries.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        to <= bytes@.len(),
    ensures
        forall|k: int|
            from <= k < (match r {
                Some(i) => i as int,
                None => to as int,
            }) ==> #[trigger] bytes@[k] != byte,
        r matches Some(i) ==> from <= i < to && bytes@[i as int] == byte,
        final(reads)@ <= old(reads)@ + (match r {
            Some(i) => i - from,
            None => dist(from as int, to as int),
        }) + 1,
)]
fn find_byte(bytes: &[u8], from: usize, to: usize, byte: u8) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            i <= to || i == from,
            to <= bytes@.len(),
            forall|k: int| from <= k < i ==> #[trigger] bytes@[k] != byte,
            reads@ <= old(reads)@ + (i - from),
        decreases to - i,
    ))]
    while i < to {
        #[cfg(test)]
        note_read();
        proof! { *reads = Ghost(reads@ + 1); }
        if bytes[i] == byte {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first run of `width` closing braces inside `from..to`. Reads at most four bytes for each
/// position it tries.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        to <= bytes@.len(),
        1 <= width <= 4,
    ensures
        forall|k: int|
            from <= k && (match r {
                Some(i) => k < i,
                None => k + width <= to,
            }) ==> !#[trigger] closes_run(bytes@, k, width as int),
        r matches Some(i) ==> from <= i && i + width <= to && forall|k: int|
            i <= k < i + width ==> bytes@[k] == 125u8,
        final(reads)@ <= old(reads)@ + 4 * (match r {
            Some(i) => i - from,
            None => dist(from as int, to as int),
        }) + 4,
)]
fn find_close(bytes: &[u8], from: usize, to: usize, width: usize) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            forall|k: int| from <= k < i ==> !#[trigger] closes_run(bytes@, k, width as int),
            i <= to || i == from,
            to <= bytes@.len(),
            1 <= width <= 4,
            reads@ <= old(reads)@ + 4 * (i - from),
        decreases to - i,
    ))]
    while i < to && to - i >= width {
        proof_decl! { let ghost before = reads@; }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= k <= width,
                i + width <= to <= bytes@.len(),
                forall|m: int| i <= m < i + k ==> bytes@[m] == 125u8,
                reads@ == before + k,
            decreases width - k,
        ))]
        while k < width && bytes[i + k] == b'}' {
            proof! { *reads = Ghost(reads@ + 1); }
            k += 1;
        }
        // The read that stopped the run, when there is one.
        proof! {
            *reads =
            Ghost(
                reads@ + if k < width {
                    1int
                } else {
                    0int
                },
            );
        }
        if k == width {
            return Some(i);
        }
        proof! {
            assert(bytes@[i + k] != 125u8);
        }
        i += 1;
    }
    None
}

/// The run of backslashes that ends at byte `open`. Reads one byte for each, and the one that
/// ends the run.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        open <= bytes@.len(),
    ensures
        r == backslashes(bytes@, open as int),
        final(reads)@ <= old(reads)@ + r + 1,
)]
fn backslash_run(bytes: &[u8], open: usize) -> usize {
    let mut i = open;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= open <= bytes@.len(),
            backslashes(bytes@, open as int) == (open - i) + backslashes(bytes@, i as int),
            reads@ <= old(reads)@ + (open - i),
        decreases i,
    ))]
    while i > 0 && bytes[i - 1] == b'\\' {
        proof! { *reads = Ghost(reads@ + 1); }
        i -= 1;
    }
    proof! { *reads = Ghost(reads@ + 1); }
    open - i
}

/// Where the character at char boundary `at` ends. Reads its first byte.
#[verus_spec(r =>
    with
        Ghost(to): Ghost<int>,
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        valid_utf8(bytes@),
        at < to <= bytes@.len(),
        is_char_boundary(bytes@, at as int),
        is_char_boundary(bytes@, to),
    ensures
        at < r <= to,
        r == at + lead_width(bytes@[at as int]),
        is_char_boundary(bytes@, r as int),
        final(reads)@ == old(reads)@ + 1,
)]
fn char_end(bytes: &[u8], at: usize) -> usize {
    proof! {
        lemma_char_end(bytes@, at as int);
        lemma_char_within(bytes@, at as int, to);
    }
    proof! { *reads = Ghost(reads@ + 1); }
    at + width(bytes[at])
}

/// Whether the character at char boundary `at` is white space. Reads the character: at most
/// four bytes.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        at <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), at as int),
    ensures
        r == space_at(text.spec_bytes(), at as int),
        final(reads)@ == old(reads)@ + 4,
)]
fn is_space(text: &str, at: usize) -> bool {
    proof! { *reads = Ghost(reads@ + 4); }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let rest = text.split_at(at).1;
    proof! {
        assert(rest.spec_bytes() =~= text.spec_bytes().subrange(
            at as int,
            text.spec_bytes().len() as int,
        ));
        assert(rest.spec_bytes() == encode_utf8(rest@));
        if rest@.len() > 0 {
            encode_utf8_first_scalar(rest@);
        }
    }
    match rest.chars().next() {
        Some(c) => c.is_whitespace(),
        None => false,
    }
}

/// Whether the character at char boundary `at` continues a word: variable and attribute
/// characters. Reads the character: at most four bytes.
#[expect(
    clippy::string_slice,
    reason = "`at` is a char boundary: the precondition"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        at <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), at as int),
    ensures
        final(reads)@ == old(reads)@ + 4,
)]
fn is_word(text: &str, at: usize) -> bool {
    proof! { *reads = Ghost(reads@ + 4); }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    match text[at..].chars().next() {
        Some(c) => {
            c.is_alphanumeric()
                || c == '_'
                || c == '.'
                || c == '-'
                || c == '@'
                || c == '#'
                || c == '^'
                || c == '/'
        }
        None => false,
    }
}

/// `from` past the white space of `from..to`. Reads at most five bytes for each character it
/// passes, and four for the one that stops it.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= to <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
    ensures
        from <= r <= to,
        r == skip_ref(text.spec_bytes(), from as int, to as int),
        is_char_boundary(text.spec_bytes(), r as int),
        final(reads)@ <= old(reads)@ + 5 * (r - from) + 4,
)]
fn skip_space(text: &str, from: usize, to: usize) -> usize {
    let bytes = text.as_bytes();
    proof! {
        encode_utf8_valid_utf8(text@);
    }
    let mut k = from;
    let mut more = false;
    if k < to {
        proof_with! { Tracked(reads) }
        let hit = is_space(text, k);
        more = hit;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == text.spec_bytes(),
            valid_utf8(bytes@),
            from <= k <= to <= bytes@.len(),
            is_char_boundary(bytes@, k as int),
            is_char_boundary(bytes@, to as int),
            more == (k < to && space_at(bytes@, k as int)),
            skip_ref(bytes@, k as int, to as int) == skip_ref(bytes@, from as int, to as int),
            reads@ <= old(reads)@ + 5 * (k - from) + 4,
        decreases to - k,
    ))]
    while more {
        proof_with! { Ghost(to as int), Tracked(reads) }
        let call_1 = char_end(bytes, k);
        k = call_1;
        more = false;
        if k < to {
            proof_with! { Tracked(reads) }
            let hit = is_space(text, k);
            more = hit;
        }
    }
    k
}

/// The end of the word that starts at `from`, inside `from..to`: variable and attribute
/// characters. Reads at most five bytes for each character it passes, and four for the one that
/// stops it.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= to <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
    ensures
        from <= r <= to,
        is_char_boundary(text.spec_bytes(), r as int),
        final(reads)@ <= old(reads)@ + 5 * (r - from) + 4,
)]
fn word_end(text: &str, from: usize, to: usize) -> usize {
    let bytes = text.as_bytes();
    proof! {
        encode_utf8_valid_utf8(text@);
    }
    let mut k = from;
    let mut more = false;
    if k < to {
        proof_with! { Tracked(reads) }
        let hit = is_word(text, k);
        more = hit;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == text.spec_bytes(),
            valid_utf8(bytes@),
            from <= k <= to <= bytes@.len(),
            is_char_boundary(bytes@, k as int),
            is_char_boundary(bytes@, to as int),
            more ==> k < to,
            reads@ <= old(reads)@ + 5 * (k - from) + 4,
        decreases to - k,
    ))]
    while more {
        proof_with! { Ghost(to as int), Tracked(reads) }
        let call_1 = char_end(bytes, k);
        k = call_1;
        more = false;
        if k < to {
            proof_with! { Tracked(reads) }
            let hit = is_word(text, k);
            more = hit;
        }
    }
    k
}

/// The end of the string quoted with `quote` (`"` or `'`) at `at`, inside `at..to`, quotes
/// included; an unclosed one runs to `to`. A backslash escapes the next character. The scan is
/// the toolkit's (`opentide_parse::quoted_body`, #2919) over the slice up to `to`, with no memo:
/// an unclosed string takes the rest of the tag, so it is read once. A backslash's byte at a
/// time reads what its character at a time did: a longer character's other bytes are never a
/// quote or `\`.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        valid_utf8(bytes@),
        at < to <= bytes@.len(),
        bytes@[at as int] < 0x80u8,
        quote == 0x22u8 || quote == 0x27u8,
        is_char_boundary(bytes@, at as int),
        is_char_boundary(bytes@, to as int),
    ensures
        at < r <= to,
        is_char_boundary(bytes@, r as int),
        final(reads)@ <= old(reads)@ + 2 * (r - at),
)]
fn string_end(bytes: &[u8], at: usize, to: usize, quote: u8) -> usize {
    let body = vstd::slice::slice_subrange(bytes, 0, to);
    let rule = QuoteRule {
        delim: quote,
        escape: Escape::Backslash,
        stops: ByteSet::none(),
        unescaped: ByteSet::none(),
    };
    proof! {
        assert(!rule.stops@.contains(rule.delim));
        lemma_quoted(body@, rule, at as int + 1);
    }
    proof_with! { Tracked(reads) }
    let call_1 = quoted_body(body, at + 1, rule);
    match call_1 {
        Ok(end) => {
            proof! {
                assert(bytes@[end - 1] == body@[end - 1]);
                lemma_ascii_char(bytes@, end as int - 1);
            }
            end
        }
        Err(_) => to,
    }
}

/// Whether a `"` follows `from` in `from..to`, past white space. Reads the white space and one
/// byte more.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= to <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
    ensures
        final(reads)@ <= old(reads)@ + 5 * (to - from) + 5,
)]
fn quoted_follows(text: &str, from: usize, to: usize) -> bool {
    proof_with! { Tracked(reads) }
    let next = skip_space(text, from, to);
    proof! { *reads = Ghost(reads@ + 1); }
    next < to && text.as_bytes()[next] == b'"'
}

/// Whether `bytes[from..to]` is digits and dots. Reads one byte for each.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        to <= bytes@.len(),
    ensures
        final(reads)@ <= old(reads)@ + dist(from as int, to as int),
)]
fn is_number(bytes: &[u8], from: usize, to: usize) -> bool {
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= k,
            k <= to || k == from,
            to <= bytes@.len(),
            reads@ <= old(reads)@ + (k - from),
        decreases to - k,
    ))]
    while k < to {
        proof! { *reads = Ghost(reads@ + 1); }
        if !matches!(bytes[k], b'0'..=b'9' | b'.') {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether `bytes[from..to]` is `else`. Reads at most four bytes.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= to <= bytes@.len(),
    ensures
        final(reads)@ <= old(reads)@ + 4,
)]
fn is_else(bytes: &[u8], from: usize, to: usize) -> bool {
    proof! { *reads = Ghost(reads@ + 4); }
    to - from == 4
        && bytes[from] == b'e'
        && bytes[from + 1] == b'l'
        && bytes[from + 2] == b's'
        && bytes[from + 3] == b'e'
}

/// The tokens of `text`, in order.
///
/// Proved (#2645): the scan ends on any text; the tokens are sorted, disjoint, non-empty, and
/// start and end on char boundaries inside the text; a brace token that opens a tag starts at
/// a `{{` after an even run of backslashes, so `\{{` opens no tag.
///
/// Proved (#2711): the scan reads at most `40 * len + 10` bytes (`tokens_counted`).
#[must_use]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::let_and_return,
        reason = "the binding takes the ghost result, which a build erases"
    )
)]
#[verus_spec(out =>
    ensures
        forall|k: int| 0 <= k < out@.len() ==> in_text(#[trigger] out@[k], text.spec_bytes()),
        sorted_disjoint(spans(out@)),
        braces(out@) == tags_ref(text.spec_bytes(), 0),
)]
pub fn tokens(text: &str) -> Vec<TemplateToken> {
    proof_with! { => Ghost(_reads) }
    let out = tokens_counted(text);
    out
}

/// [`tokens`] and the bytes its scans read (a ghost count): at most `40 * len + 10`. Each scan
/// reads forward from where the last tag ended (`main`, at most 32 for each byte it passes);
/// the backslashes before an opener lie between the last opener's braces and it (`run`); one
/// search for the line's end serves every tag on the line (`line`); and a search for a `{{{{/`
/// that finds none is not made again (`raw`): none starts at or after where it began, so none
/// starts at or after a later tag.
#[expect(
    clippy::too_many_lines,
    reason = "the loop invariant is the proof (#2645, #2711)"
)]
// The loop's invariants, with the accounting, need more than the default resource limit.
#[verus_verify(rlimit(200))]
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    ensures
        forall|k: int| 0 <= k < r@.len() ==> in_text(#[trigger] r@[k], text.spec_bytes()),
        sorted_disjoint(spans(r@)),
        braces(r@) == tags_ref(text.spec_bytes(), 0),
        r_ghost@ <= 40 * (text.spec_bytes().len() as int) + 10,
)]
fn tokens_counted(text: &str) -> Vec<TemplateToken> {
    let bytes = text.as_bytes();
    proof_decl! { let ghost b = bytes@; }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(b);
    }
    let len = bytes.len();
    let mut out = Vec::new();
    let mut at = 0;
    // A line break, or the end, found for an earlier tag (`searched`).
    let mut newline = len;
    let mut searched = false;
    // Where that search began.
    proof_decl! { let ghost mut searched_at: int = 0; }
    // No `{{{{/` starts at or after `dead_from`, once a search found none (`dead`).
    let mut dead = false;
    proof_decl! { let ghost mut dead_from: int = 0; }
    // The bytes read: by the scans that move on, by the backslash runs, by the line searches,
    // and by the one search for a `{{{{/` that finds none.
    proof_decl! { let tracked mut main: Ghost<int> = Ghost(0); }
    proof_decl! { let tracked mut run: Ghost<int> = Ghost(0); }
    proof_decl! { let tracked mut line: Ghost<int> = Ghost(0); }
    proof_decl! { let ghost mut raw_reads: int = 0; }
    // Past the last opener's braces: no backslash run reaches back past it.
    proof_decl! { let ghost mut lo: int = 0; }
    proof_decl! { let tracked mut scan: Ghost<int> = Ghost(0); }
    proof! {
        reveal(braces);
        assert(braces(out@) + tags_ref(b, 0) =~= tags_ref(b, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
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
            0 <= lo <= at,
            searched ==> 0 <= searched_at <= at && newline == line_ref(b, searched_at),
            lo == 0 || b[lo - 1] != 92u8,
            run@ <= lo,
            line@ <= if searched {
                newline + 1
            } else {
                0
            },
            dead ==> (dead_from <= at && forall|j: int| dead_from <= j ==> !raw_close_at(b, j)),
            raw_reads <= if dead {
                5 * len + 5
            } else {
                0
            },
            scan@ == 0,
        invariant_except_break
            main@ <= 32 * at,
            braces(out@) + tags_ref(b, at as int) == tags_ref(b, 0),
        ensures
            braces(out@) == tags_ref(b, 0),
            main@ <= 32 * len + 2,
        decreases b.len() - at,
    ))]
    loop {
        proof_decl! { let ghost main_before_open = main@; }
        proof_with! { Tracked(&mut main) }
        let found = find_open(bytes, at);
        proof_decl! { let ghost from = at as int; }
        proof_decl! { let ghost before = braces(out@); }
        proof! { lemma_first_open(b, from, found); }
        #[expect(clippy::manual_let_else, reason = "Verus reads no `let ... else`")]
        let open = match found {
            Some(open) => open,
            None => {
                proof! {
                    reveal(tags_ref);
                    assert(braces(out@) =~= braces(out@) + tags_ref(b, at as int));
                    // The scan for the next `{{` ran to the end: it is paid for by the bytes it
                    // passed.
                    assert(dist(at as int, len as int) <= len - at);
                    assert(main@ <= main_before_open + 2 * (len - at) + 2);
                }
                break;
            }
        };
        proof! {
            lemma_ascii_char(b, open as int);
            lemma_ascii_char(b, open + 1);
            assert(at <= open);
            lemma_run_within(b, open as int, lo);
        }
        // `\{{x}}` renders as written: an odd run of backslashes escapes the braces.
        proof_with! { Tracked(&mut run) }
        let slashes = backslash_run(bytes, open);
        if slashes % 2 == 1 {
            proof! {
                // `find_open` read `2 * (open - at) + 2` bytes, and `at` moves to `open + 2`.
                lo = open as int + 2;
                lemma_escaped(b, from, open as int);
            }
            at = open + 2;
            continue;
        }
        // `{{{{` opens a raw tag, `{{{` an unescaped variable; any other run is a tag whose first
        // two braces are the open.

        let mut width = 2;
        proof_decl! { let ghost mut width_reads: int = 0; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == b.len(),
                2 <= width <= 4,
                open + width <= b.len(),
                width >= 3 ==> b[open + 2] == 123u8,
                width >= 4 ==> b[open + 3] == 123u8,
                bytes@ == b,
                valid_utf8(b),
                is_char_boundary(b, (open + width) as int),
                width_reads <= width - 2,
            decreases 4 - width,
        ))]
        while width < 4 && open + width < len && bytes[open + width] == b'{' {
            proof! {
                lemma_ascii_char(b, (open + width) as int);
                width_reads = width_reads + 1;
            }
            width += 1;
        }
        proof! { lemma_width(b, open as int, width as int); }
        let raw = width == 4;
        let body_start = open + width;
        // The first line break at or after `body_start`: the one found for an earlier tag, if
        // it is not behind, as no line break lies between that tag and it (one search per
        // line, not per tag: a long line of tags was quadratic).
        if !(searched && body_start <= newline) {
            proof_decl! { let ghost old_newline = newline; }
            proof_decl! { let ghost was_searched = searched; }
            proof_with! { Tracked(&mut line) }
            let call_1 = find_byte(bytes, body_start, bytes.len(), b'\n');
            newline = match call_1 {
                Some(n) => n,
                None => bytes.len(),
            };
            searched = true;
            proof! {
                lemma_first_byte(b, body_start as int, b.len() as int, 10u8, call_1);
                lemma_line_end(b, body_start as int, call_1);
                searched_at = body_start as int;
                // The search began behind the last one's end, so it reads only past it.
                assert(line@ <= if was_searched {
                    old_newline + 1
                } else {
                    0
                } + (newline - body_start) + 1);
            };
        }
        let line_end = newline;
        proof! {
            lemma_line(b, searched_at, body_start as int);
            if line_end < b.len() {
                lemma_ascii_char(b, line_end as int);
            }
        }
        proof_with! { Tracked(&mut main) }
        let call_2 = find_close(bytes, body_start, line_end, width);
        let (body_end, closed) = match call_2 {
            Some(n) => (n, true),
            None => (line_end, false),
        };
        proof! {
            lemma_first_close(b, body_start as int, line_end as int, width as int, call_2);
            if closed {
                lemma_ascii_char(b, body_end as int);
                assert(b[body_end as int] == 125u8);
                lemma_ascii_char(b, (body_end + width - 1) as int);
            }
        }
        proof_with! { Ghost(b) }
        push(&mut out, open, body_start, TemplateClass::Brace);
        if body_start < body_end && bytes[body_start] == b'!' {
            proof_with! { Ghost(b) }
            push(&mut out, body_start, body_end, TemplateClass::Comment);
        } else {
            proof_with! { Tracked(&mut main) }
            tag_body(text, body_start, body_end, raw, &mut out);
        }
        at = body_end;
        if closed {
            proof_with! { Ghost(b) }
            push(&mut out, body_end, body_end + width, TemplateClass::Brace);
            at = body_end + width;
        }
        proof! {
            lo = open as int + 2;
        }
        proof! {
            if !raw && closed {
                lemma_next_plain(b, width as int, body_start as int, body_end as int, at as int);
            }
        }
        if raw && closed {
            // The text up to the matching `{{{{/` is not a template.
            proof_with! { Tracked(&mut main) }
            let first = skip_space(text, body_start, body_end);
            let is_closing = first < body_end && bytes[first] == b'/';
            proof! {
                if is_closing {
                    lemma_next_plain(b, 4, body_start as int, body_end as int, at as int);
                }
            }
            if !is_closing {
                if dead {
                    // No `{{{{/` starts at or after where an earlier search began, so none
                    // starts at or after `at`: the search would find none.
                    proof! {
                        lemma_first_raw(b, at as int, None);
                        lemma_next_raw(b, body_start as int, body_end as int, at as int, None);
                    }
                } else {
                    proof_decl! { let ghost searched_from = at as int; }
                    proof_with! { Tracked(&mut scan) }
                    let call_3 = find_raw_close(bytes, at);
                    proof! {
                        lemma_first_raw(b, at as int, call_3);
                        lemma_next_raw(b, body_start as int, body_end as int, at as int, call_3);
                    }
                    match call_3 {
                        Some(n) => {
                            proof! {
                                lemma_ascii_char(b, n as int);
                            }
                            // The search moved `at` on by what it read.
                            proof! { main = Ghost(main@ + scan@); }
                            at = n;
                        }
                        None => {
                            dead = true;
                            proof! {
                                dead_from = searched_from;
                                raw_reads = scan@;
                            };
                        }
                    }
                    proof! { scan = Ghost(0); }
                }
            }
        }
        proof! {
            let close = if closed {
                Some(body_end as int)
            } else {
                None
            };
            assert(at == match close {
                Some(end) => next_ref(b, width as int, body_start as int, end, end + width),
                None => line_end as int,
            });
            lemma_tag(b, from, open as int, close, at as int, before, tags_ref(b, 0));
            assert(braces(out@) =~= before + tag_braces(open as int, body_start as int, close));
        }
    }
    proof! {
        let s = spans(out@);
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k].0 <= s[k].1 by {
            assert(in_text(out@[k], b));
        }
        assert forall|k: int| 0 <= k < s.len() - 1 implies #[trigger] s[k].1 <= s[k + 1].0 by {
            assert(out@[k].end <= out@[k + 1].start);
        }
        lemma_sorted_disjoint_from_neighbours(s);
    }
    proof_decl! { let ghost total = main@ + run@ + line@ + raw_reads; }
    proof_with! { |= Ghost(total) }
    out
}

/// The tokens of the tag body `text[start..end]`, and the bytes its scans read: at most 23 for
/// each byte of the body and nine more.
#[expect(
    clippy::too_many_lines,
    reason = "the classes in the order the lexer tries them"
)]
#[verus_spec(
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        start <= end <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
        is_char_boundary(text.spec_bytes(), end as int),
        lexed(old(out)@, text.spec_bytes(), start as int),
    ensures
        lexed(final(out)@, text.spec_bytes(), end as int),
        braces(final(out)@) == braces(old(out)@),
        forall|k: int|
            start <= k < end && is_char_boundary(text.spec_bytes(), k) && !space_at(
                text.spec_bytes(),
                k,
            ) ==> #[trigger] held(final(out)@, k),
        final(reads)@ <= old(reads)@ + 23 * (end - start) + 9,
)]
fn tag_body(text: &str, start: usize, end: usize, raw: bool, out: &mut Vec<TemplateToken>) {
    let bytes = text.as_bytes();
    proof_decl! { let ghost b = bytes@; }
    proof! {
        encode_utf8_valid_utf8(text@);
    }
    let mut at = start;
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b == bytes@,
            b == text.spec_bytes(),
            valid_utf8(b),
            start <= at <= end <= b.len(),
            is_char_boundary(b, at as int),
            is_char_boundary(b, end as int),
            lexed(out@, b, at as int),
            braces(out@) == braces(old(out)@),
            forall|k: int|
                start <= k < at && is_char_boundary(b, k) && !space_at(b, k) ==> #[trigger] held(
                    out@,
                    k,
                ),
            // Each token costs at most 18 for each byte; the first word costs more, once.
            reads@ <= old(reads)@ + 18 * (at - start) + if first {
                0
            } else {
                5 * (end - start) + 9
            },
        decreases end - at,
    ))]
    while at < end {
        proof_decl! { let ghost before = reads@; }
        let lead = bytes[at];
        proof! { *reads = Ghost(reads@ + 1); }
        proof_with! { Tracked(reads) }
        let call_1 = is_space(text, at);
        if call_1 {
            proof_with! { Ghost(end as int), Tracked(reads) }
            let call_2 = char_end(bytes, at);
            proof! {
                assert forall|k: int| at < k < call_2 implies !is_char_boundary(b, k) by {
                    if is_char_boundary(b, k) {
                        lemma_char_within(b, at as int, k);
                    }
                }
            }
            at = call_2;
            continue;
        }
        let quoted = lead == b'"' || lead == b'\'';
        let stop = if quoted {
            proof_with! { Tracked(reads) }
            string_end(bytes, at, end, lead)
        } else if lead == b'[' {
            proof! {
                lemma_ascii_char(b, at as int);
            }
            proof_with! { Tracked(reads) }
            let call_3 = find_byte(bytes, at, end, b']');
            let close = match call_3 {
                Some(n) => {
                    proof! {
                        lemma_ascii_char(b, n as int);
                    }
                    n + 1
                }
                None => end,
            };
            proof_with! { Tracked(reads) }
            word_end(text, close, end)
        } else {
            proof_with! { Tracked(reads) }
            let word = word_end(text, at, end);
            if word == at {
                // No word starts here: the character alone.
                proof_with! { Ghost(end as int), Tracked(reads) }
                char_end(bytes, at)
            } else {
                word
            }
        };
        proof! {
            if lead < 0x80 {
                lemma_ascii_char(b, at as int);
            }
        }
        // The reads so far: the white space test, the lead, and the token's scan.
        proof_decl! { let ghost scanned = reads@; }
        proof! { assert(at < stop); }
        proof! { assert(scanned <= before + 1 + 4 + 6 * (stop - at) + 4); }
        // The reads of what class it is: for each branch, at most `stop - at` more bytes, and
        // the first word's checks once.
        if quoted {
            proof_with! { Ghost(b) }
            push(out, at, stop, TemplateClass::String);
        } else if lead == b'@' {
            proof_with! { Ghost(b) }
            push(out, at, stop, TemplateClass::Property);
        } else if (lead == b'#' || lead == b'^' || lead == b'/') && first {
            if is_conditional(text, at + 1, stop) {
                proof_with! { Ghost(b) }
                push(out, at, stop, TemplateClass::Keyword);
            } else if lead == b'/' && is_helper(text, at + 1, stop) {
                // `{{{{/raw}}}}`.
                proof_with! { Ghost(b) }
                push(out, at, stop, TemplateClass::Function);
            } else {
                proof_with! { Ghost(b) }
                push(out, at, stop, TemplateClass::Unknown);
            }
        } else {
            let mut number = false;
            if is_digit(lead) {
                proof_with! { Tracked(reads) }
                let n = is_number(bytes, at, stop);
                number = n;
            }
            if number {
                proof_with! { Ghost(b) }
                push(out, at, stop, TemplateClass::Number);
            } else if first && is_helper(text, at, stop) {
                proof_with! { Ghost(b) }
                push(out, at, stop, TemplateClass::Function);
            } else {
                let mut keyword = false;
                if first {
                    let mut named = raw;
                    if !named {
                        proof_with! { Tracked(reads) }
                        let e = is_else(bytes, at, stop);
                        named = e;
                    }
                    if named && is_conditional(text, at, stop) {
                        keyword = true;
                    }
                }
                if keyword {
                    // A raw tag names its conditional without the sigil: `{{{{is_match "a" "b"}}}}`.
                    proof_with! { Ghost(b) }
                    push(out, at, stop, TemplateClass::Keyword);
                } else {
                    let mut quoted_args = false;
                    if first {
                        proof_with! { Tracked(reads) }
                        let q = quoted_follows(text, stop, end);
                        quoted_args = q;
                    }
                    if quoted_args {
                        // A word with quoted arguments is a helper or a conditional, never a variable.
                        proof_with! { Ghost(b) }
                        push(out, at, stop, TemplateClass::Unknown);
                    } else {
                        // `service.name`, `[dot.key].name`: the key is the variable, the rest its property.
                        let split = if lead == b'[' {
                            proof_with! { Tracked(reads) }
                            let call_4 = find_byte(bytes, at, stop, b']');
                            match call_4 {
                                Some(n) => {
                                    proof! {
                                        lemma_ascii_char(b, n as int);
                                    }
                                    n + 1
                                }
                                None => stop,
                            }
                        } else {
                            proof_with! { Tracked(reads) }
                            let call_5 = find_byte(bytes, at, stop, b'.');
                            match call_5 {
                                Some(n) => {
                                    proof! {
                                        lemma_ascii_char(b, n as int);
                                    }
                                    n
                                }
                                None => stop,
                            }
                        };
                        proof_with! { Ghost(b) }
                        push(out, at, split, TemplateClass::Variable);
                        proof_with! { Ghost(b) }
                        push(out, split, stop, TemplateClass::Property);
                    }
                }
            }
        }
        first = false;
        at = stop;
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether a `{{` starts at `i`.
pub open spec fn opens_at(bytes: Seq<u8>, i: int) -> bool {
    0 <= i && i + 1 < bytes.len() && bytes[i] == 123u8 && bytes[i + 1] == 123u8
}

/// Whether `width` closing braces start at `i`.
pub open spec fn closes_run(bytes: Seq<u8>, i: int, width: int) -> bool {
    &&& 0 <= i
    &&& i + width <= bytes.len()
    &&& forall|k: int| i <= k < i + width ==> #[trigger] bytes[k] == 125u8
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

/// The ranges of the brace tokens, in order.
#[verifier::opaque]
pub open spec fn braces(tokens: Seq<TemplateToken>) -> Seq<(int, int)>
    decreases tokens.len(),
{
    if tokens.len() == 0 {
        Seq::empty()
    } else {
        let before = braces(tokens.drop_last());
        let last = tokens.last();
        if last.class is Brace {
            before.push((last.start as int, last.end as int))
        } else {
            before
        }
    }
}

/// Whether a token holds byte `k`.
pub open spec fn held(tokens: Seq<TemplateToken>, k: int) -> bool {
    exists|j: int| 0 <= j < tokens.len() && (#[trigger] tokens[j]).start <= k < tokens[j].end
}

/// Whether the character that starts at `i` is white space (`char::is_whitespace`).
pub open spec fn space_at(bytes: Seq<u8>, i: int) -> bool {
    let rest = bytes.subrange(i, bytes.len() as int);
    rest.len() > 0 && exists|c: char| #[trigger]
        is_white_space(c) && c as u32 == decode_first_scalar(rest)
}

/// `i` past the white space before `to`.
pub open spec fn skip_ref(bytes: Seq<u8>, i: int, to: int) -> int
    decreases to - i,
{
    if 0 <= i < to && to <= bytes.len() && space_at(bytes, i) && 0 < lead_width(bytes[i]) <= to
        - i {
        skip_ref(bytes, i + lead_width(bytes[i]), to)
    } else {
        i
    }
}

/// The first `{{` at or after `i`.
#[verifier::opaque]
pub open spec fn first_open(bytes: Seq<u8>, i: int) -> Option<int>
    decreases bytes.len() - i,
{
    if i + 1 >= bytes.len() {
        None
    } else if opens_at(bytes, i) {
        Some(i)
    } else {
        first_open(bytes, i + 1)
    }
}

/// The first `byte` in `i..to`.
#[verifier::opaque]
pub open spec fn first_byte(bytes: Seq<u8>, i: int, to: int, byte: u8) -> Option<int>
    decreases to - i,
{
    if i >= to {
        None
    } else if bytes[i] == byte {
        Some(i)
    } else {
        first_byte(bytes, i + 1, to, byte)
    }
}

/// The first run of `width` closing braces that starts at or after `i` and ends by `to`.
#[verifier::opaque]
pub open spec fn first_close(bytes: Seq<u8>, i: int, to: int, width: int) -> Option<int>
    decreases to - i,
{
    if i + width > to || width < 1 {
        None
    } else if closes_run(bytes, i, width) {
        Some(i)
    } else {
        first_close(bytes, i + 1, to, width)
    }
}

/// The first `{{{{/` at or after `i`.
#[verifier::opaque]
pub open spec fn first_raw(bytes: Seq<u8>, i: int) -> Option<int>
    decreases bytes.len() - i,
{
    if i + 5 > bytes.len() {
        None
    } else if raw_close_at(bytes, i) {
        Some(i)
    } else {
        first_raw(bytes, i + 1)
    }
}

/// The end of the line that `i` is on.
#[verifier::opaque]
pub open spec fn line_ref(bytes: Seq<u8>, i: int) -> int {
    match first_byte(bytes, i, bytes.len() as int, 10u8) {
        Some(n) => n,
        None => bytes.len() as int,
    }
}

/// The braces that open a tag at `i`: two, three (`{{{`, unescaped) or four (`{{{{`, raw).
#[verifier::opaque]
pub open spec fn width_ref(bytes: Seq<u8>, i: int) -> int {
    if i + 2 < bytes.len() && bytes[i + 2] == 123u8 {
        if i + 3 < bytes.len() && bytes[i + 3] == 123u8 {
            4
        } else {
            3
        }
    } else {
        2
    }
}

/// Where the text goes on after a tag whose body is `body..end` and whose closing braces end at
/// `after`: a raw tag that is no closing one (`{{{{/raw}}}}`) hides the text up to the next `{{{{/`.
#[verifier::opaque]
pub open spec fn next_ref(bytes: Seq<u8>, width: int, body: int, end: int, after: int) -> int {
    let first = skip_ref(bytes, body, end);
    if width == 4 && !(first < end && bytes[first] == 47u8) {
        match first_raw(bytes, after) {
            Some(n) => n,
            None => after,
        }
    } else {
        after
    }
}

/// The braces of the tags at or after `at`: what the brace tokens of [`tokens`] are held to. A tag
/// opens at the first `{{` that no backslash escapes. Its body ends at as many closing braces, or,
/// unclosed, at the end of its line. Each search starts afresh here; the code keeps what an earlier
/// one found.
#[verifier::opaque]
pub open spec fn tags_ref(bytes: Seq<u8>, at: int) -> Seq<(int, int)>
    decreases bytes.len() - at,
{
    match first_open(bytes, at) {
        None => Seq::empty(),
        Some(open) => if open < at || open + 1 >= bytes.len() {
            Seq::empty()
        } else if backslashes(bytes, open) % 2 == 1 {
            tags_ref(bytes, open + 2)
        } else {
            let width = width_ref(bytes, open);
            let body = open + width;
            let line = line_ref(bytes, body);
            match first_close(bytes, body, line, width) {
                None => if !(at < line <= bytes.len()) {
                    seq![(open, body)]
                } else {
                    seq![(open, body)] + tags_ref(bytes, line)
                },
                Some(end) => {
                    let next = next_ref(bytes, width, body, end, end + width);
                    if !(at < next <= bytes.len()) {
                        seq![(open, body), (end, end + width)]
                    } else {
                        seq![(open, body), (end, end + width)] + tags_ref(bytes, next)
                    }
                },
            }
        },
    }
}

/// The braces of the tag that opens at `open`, whose body starts at `body` and ends at `close`, or is
/// unclosed.
pub open spec fn tag_braces(open: int, body: int, close: Option<int>) -> Seq<(int, int)> {
    match close {
        Some(end) => seq![(open, body), (end, end + (body - open))],
        None => seq![(open, body)],
    }
}

/// An escaped `{{` opens no tag.
proof fn lemma_escaped(bytes: Seq<u8>, at: int, open: int)
    requires
        first_open(bytes, at) == Some(open),
        at <= open,
        open + 1 < bytes.len(),
        backslashes(bytes, open) % 2 == 1,
    ensures
        tags_ref(bytes, at) == tags_ref(bytes, open + 2),
{
    reveal(tags_ref);
}

/// One step of the scan: the tag at `open`, then the tags from `next` on.
proof fn lemma_tag(
    bytes: Seq<u8>,
    at: int,
    open: int,
    close: Option<int>,
    next: int,
    before: Seq<(int, int)>,
    all: Seq<(int, int)>,
)
    requires
        first_open(bytes, at) == Some(open),
        at <= open < next <= bytes.len(),
        open + 1 < bytes.len(),
        backslashes(bytes, open) % 2 == 0,
        ({
            let width = width_ref(bytes, open);
            let body = open + width;
            &&& close == first_close(bytes, body, line_ref(bytes, body), width)
            &&& next == match close {
                Some(end) => next_ref(bytes, width, body, end, end + width),
                None => line_ref(bytes, body),
            }
        }),
        before + tags_ref(bytes, at) == all,
    ensures
        (before + tag_braces(open, open + width_ref(bytes, open), close)) + tags_ref(bytes, next)
            == all,
{
    reveal(tags_ref);
    let tag = tag_braces(open, open + width_ref(bytes, open), close);
    assert(tags_ref(bytes, at) =~= tag + tags_ref(bytes, next));
    assert(before + (tag + tags_ref(bytes, next)) =~= (before + tag) + tags_ref(bytes, next));
}

/// A search's result as a position.
pub open spec fn place(r: Option<usize>) -> Option<int> {
    match r {
        Some(n) => Some(n as int),
        None => None,
    }
}

/// What `find_open` returns is the first.
proof fn lemma_first_open(bytes: Seq<u8>, i: int, r: Option<usize>)
    requires
        0 <= i,
        r matches Some(n) ==> i <= n && opens_at(bytes, n as int),
        forall|k: int|
            i <= k < (match r {
                Some(n) => n as int,
                None => bytes.len() as int,
            }) ==> !#[trigger] opens_at(bytes, k),
    ensures
        first_open(bytes, i) == place(r),
    decreases bytes.len() - i,
{
    reveal(first_open);
    if i + 1 < bytes.len() && !opens_at(bytes, i) {
        lemma_first_open(bytes, i + 1, r);
    }
}

/// What `find_byte` returns is the first.
proof fn lemma_first_byte(bytes: Seq<u8>, i: int, to: int, byte: u8, r: Option<usize>)
    requires
        0 <= i,
        to <= bytes.len(),
        r matches Some(n) ==> i <= n < to && bytes[n as int] == byte,
        forall|k: int|
            i <= k < (match r {
                Some(n) => n as int,
                None => to,
            }) ==> #[trigger] bytes[k] != byte,
    ensures
        first_byte(bytes, i, to, byte) == place(r),
    decreases to - i,
{
    reveal(first_byte);
    if i < to && bytes[i] != byte {
        lemma_first_byte(bytes, i + 1, to, byte, r);
    }
}

/// What `find_close` returns is the first.
proof fn lemma_first_close(bytes: Seq<u8>, i: int, to: int, width: int, r: Option<usize>)
    requires
        0 <= i,
        1 <= width,
        to <= bytes.len(),
        r matches Some(n) ==> i <= n && n + width <= to && closes_run(bytes, n as int, width),
        forall|k: int|
            i <= k && (match r {
                Some(n) => k < n,
                None => k + width <= to,
            }) ==> !#[trigger] closes_run(bytes, k, width),
    ensures
        first_close(bytes, i, to, width) == place(r),
    decreases to - i,
{
    reveal(first_close);
    if i + width <= to && !closes_run(bytes, i, width) {
        lemma_first_close(bytes, i + 1, to, width, r);
    }
}

/// What `find_raw_close` returns is the first.
proof fn lemma_first_raw(bytes: Seq<u8>, i: int, r: Option<usize>)
    requires
        0 <= i,
        r matches Some(n) ==> i <= n && raw_close_at(bytes, n as int),
        forall|k: int|
            i <= k && (r matches Some(n) ==> k < n) ==> !#[trigger] raw_close_at(bytes, k),
    ensures
        first_raw(bytes, i) == place(r),
    decreases bytes.len() - i,
{
    reveal(first_raw);
    if i + 5 <= bytes.len() && !raw_close_at(bytes, i) {
        lemma_first_raw(bytes, i + 1, r);
    }
}

/// `find_byte` finds the end of the line.
proof fn lemma_line_end(bytes: Seq<u8>, i: int, r: Option<usize>)
    requires
        first_byte(bytes, i, bytes.len() as int, 10u8) == place(r),
    ensures
        line_ref(bytes, i) == match r {
            Some(n) => n as int,
            None => bytes.len() as int,
        },
{
    reveal(line_ref);
}

/// The loop that counts an opener's braces stops at `width`.
proof fn lemma_width(bytes: Seq<u8>, open: int, width: int)
    requires
        2 <= width <= 4,
        0 <= open,
        open + width <= bytes.len(),
        width >= 3 ==> bytes[open + 2] == 123u8,
        width >= 4 ==> bytes[open + 3] == 123u8,
        width < 4 && open + width < bytes.len() ==> bytes[open + width] != 123u8,
    ensures
        width_ref(bytes, open) == width,
{
    reveal(width_ref);
}

/// Where the text goes on after a tag that is not raw, or closes a raw one.
proof fn lemma_next_plain(bytes: Seq<u8>, width: int, body: int, end: int, after: int)
    requires
        ({
            let first = skip_ref(bytes, body, end);
            width != 4 || first < end && bytes[first] == 47u8
        }),
    ensures
        next_ref(bytes, width, body, end, after) == after,
{
    reveal(next_ref);
}

/// Where the text goes on after a raw tag.
proof fn lemma_next_raw(bytes: Seq<u8>, body: int, end: int, after: int, r: Option<usize>)
    requires
        ({
            let first = skip_ref(bytes, body, end);
            !(first < end && bytes[first] == 47u8)
        }),
        first_raw(bytes, after) == place(r),
    ensures
        next_ref(bytes, 4, body, end, after) == match r {
            Some(n) => n as int,
            None => after,
        },
{
    reveal(next_ref);
}

/// Two places with no line break between them are on one line.
proof fn lemma_line(bytes: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= line_ref(bytes, i),
        j <= bytes.len(),
    ensures
        line_ref(bytes, j) == line_ref(bytes, i),
    decreases j - i,
{
    reveal(line_ref);
    reveal(first_byte);
    if i < j {
        lemma_line(bytes, i + 1, j);
    }
}

/// The distance from `from` to `to`, 0 when `from` is past it.
pub open spec fn dist(from: int, to: int) -> int {
    if to > from {
        to - from
    } else {
        0
    }
}

/// A `{{{{/` starts at `i`.
pub open spec fn raw_close_at(bytes: Seq<u8>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 5 <= bytes.len()
    &&& bytes[i] == 123u8
    &&& bytes[i + 1] == 123u8
    &&& bytes[i + 2] == 123u8
    &&& bytes[i + 3] == 123u8
    &&& bytes[i + 4] == 47u8
}

/// The run of backslashes that ends at byte `i` is at most `i - lo` when no backslash ends at
/// `lo - 1`: the runs before two tags' openers never overlap.
proof fn lemma_run_within(bytes: Seq<u8>, i: int, lo: int)
    requires
        0 <= lo <= i <= bytes.len(),
        lo == 0 || bytes[lo - 1] != 92u8,
    ensures
        backslashes(bytes, i) <= i - lo,
    decreases i - lo,
{
    if i > lo && i > 0 && i <= bytes.len() && bytes[i - 1] == 92u8 {
        lemma_run_within(bytes, i - 1, lo);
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

    /// A long run of closed raw tags with no `{{{{/` after them is read in time linear in its
    /// length: a search that finds no `{{{{/` is not made again (#2711). Each raw tag searched
    /// the rest of the text for one, so a text of `n` of them was read `n` times over.
    #[test]
    fn raw_tags_without_a_raw_close_read_each_byte_a_bounded_number_of_times() {
        // Counted, so it fails at once without the memo: 2 000 raw tags would make the
        // searches read millions of positions.
        let text = "{{{{a}}}}".repeat(2_000);
        READ.with(|read| read.set(0));
        let _ = tokens(&text);
        let read = READ.with(std::cell::Cell::get);
        assert!(
            read <= 3 * text.len(),
            "the searches read {read} positions of {}",
            text.len()
        );
    }

    /// The same at a size where the unfixed scan does not finish.
    #[test]
    fn raw_tags_without_a_raw_close_are_linear() {
        let small = "{{{{a}}}} ".repeat(50);
        assert_eq!(tokens(&small), tokens_as_before(&small));
        let text = "{{{{a}}}}".repeat(150_000);
        let started = std::time::Instant::now();
        let found = tokens(&text);
        assert_eq!(found.len(), 3 * 150_000);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(20),
            "{} tokens took {:?}",
            found.len(),
            started.elapsed()
        );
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
