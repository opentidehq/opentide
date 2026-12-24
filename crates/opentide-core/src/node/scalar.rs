//! What a YAML scalar says: the one reader of the workspace (#4757). The
//! loader takes every scalar's text from it, so it is what deploy sends, and
//! opentide-analysis places a scalar's text in the file with it, so it is
//! what `validate` checks.
//!
//! The tokenizer (saphyr-parser) says where a scalar starts and ends and
//! which style it has, and refuses what is not YAML. This module reads the
//! text between those marks: folding, escapes, indentation and chomping.
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`): [`read`] gives a text
//! exactly when the reference has a value, and it is that value. The
//! reference is `scalar_value`'s, in the `verus!` block at the end: plain
//! recursive functions over the bytes, one production of YAML 1.2.2 at a
//! time, each naming its section, which can be checked against the
//! specification without reading the code. Every byte of the text has its
//! source byte, in order and inside the scalar ([`ScalarBuf`], `span_map`).
//!
//! Not proved: that the marks are right (the tokenizer's), and that text the
//! tokenizer refuses is refused: a line of a quoted scalar with too little
//! indentation, a leading blank line longer than the first line of a block
//! scalar. The reader is given them only in a file that does not load, and
//! reads them as text.

#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::is_char_value;
#[cfg(verus_keep_ghost)]
use opentide_spec::{hex_digit, lemma_ascii_char};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_scalar, encode_utf8, encode_utf8_push, encode_utf8_valid_utf8, is_char_boundary,
    is_char_boundary_start_end_of_seq, valid_utf8,
};

use super::span_map::{MAX_POS, ScalarBuf};
use crate::text::{cut, next_line_in};
#[cfg(verus_keep_ghost)]
use crate::text::{is_break_byte, line_break_len};

/// How a scalar is written, as the tokenizer read it. The first character
/// does not tell a block scalar: in a flow collection a `|` is text.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// Quoted or plain: the first character says which.
    Flow,
    /// A block scalar (`|` or `>`), held by the block collection at this
    /// column (from 0); `None` for the document's root.
    Block(Option<usize>),
}

/// What a scalar says: its text, and the line breaks that chomping keeps
/// after a block scalar's last line of text, which are apart because a query
/// does without them.
#[verus_verify]
#[derive(Debug)]
pub struct ScalarText {
    content: ScalarBuf,
    breaks: usize,
}

#[verus_verify]
impl ScalarText {
    /// A scalar that ends in no line break of its own.
    #[verus_spec(r => ensures r.value() =~= content.bytes_view())]
    fn whole(content: ScalarBuf) -> Self {
        Self { content, breaks: 0 }
    }

    /// The text without the line breaks that end a block scalar, and its map,
    /// and how many they are.
    #[must_use]
    #[verus_spec(r => ensures r.0.bytes_view() + line_feeds(r.1 as nat) == self.value())]
    pub fn into_parts(self) -> (ScalarBuf, usize) {
        (self.content, self.breaks)
    }

    /// The scalar's value.
    #[must_use]
    #[verus_spec(r => ensures encode_utf8(r@) == self.value())]
    pub fn into_text(self) -> String {
        let mut text = self.content.into_text();
        proof_decl! { let ghost content = encode_utf8(text@); }
        let mut k = 0;
        proof! { assert(content + line_feeds(0) =~= content); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= self.breaks,
                encode_utf8(text@) == content + line_feeds(k as nat),
            decreases self.breaks - k,
        ))]
        while k < self.breaks {
            proof! {
                encode_utf8_push(text@, '\n');
                lemma_encode_ascii('\n');
                assert(content + line_feeds(k as nat) + seq![10u8] =~= content + line_feeds((k + 1) as nat));
            }
            text.push('\n');
            k += 1;
        }
        text
    }
}

/// The styles of a flow scalar.
#[verus_verify]
#[derive(Clone, Copy)]
enum Style {
    Plain,
    Single,
    Double,
}

/// What a block scalar does with its final line breaks.
#[verus_verify]
#[derive(Clone, Copy)]
enum Chomp {
    /// `-`: none is kept.
    Strip,
    /// No indicator: one is kept.
    Clip,
    /// `+`: every one is kept.
    Keep,
}

/// A block scalar's header, and where the line below it starts.
#[verus_verify]
#[derive(Clone, Copy)]
struct Header {
    folded: bool,
    chomp: Chomp,
    /// The indentation indicator, 1 to 9.
    digit: Option<usize>,
    body: usize,
}

/// The lines of a block scalar read so far.
#[verus_verify]
#[derive(Clone, Copy)]
struct Lines {
    /// The last content line, and whether it starts with a blank.
    last: Option<bool>,
    /// Where its line break is.
    last_break: usize,
    /// Where the empty lines after it start.
    gap: usize,
    /// How many they are.
    empty: usize,
}

/// Reads the scalar written at `at..end` in `source`: its text, each byte on
/// the source byte it comes from. `None` when it is not one (a quote that
/// never closes, an escape YAML does not have, a header that is not one, a
/// comment between the lines of a plain scalar), or
/// when `at..end` is not a range of `source`.
///
/// Proved: on a range of `source`, the text is `scalar_value`'s, and `None`
/// is its `None`.
#[must_use]
#[verus_spec(r =>
    ensures
        at <= end && is_char_boundary(source.spec_bytes(), at as int) && is_char_boundary(
            source.spec_bytes(),
            end as int,
        ) && form_ok(form) ==> reads(
            r,
            scalar_value(source.spec_bytes().subrange(at as int, end as int), form),
        ),
)]
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus specifies `as_bytes`, not `str::len`"
)]
pub fn read(source: &str, at: usize, end: usize, form: Form) -> Option<ScalarText> {
    let len = source.as_bytes().len();
    proof! {
        encode_utf8_valid_utf8(source@);
        reveal_with_fuel(is_char_boundary, 1);
    }
    if at > end || end > len || !source.is_char_boundary(at) || !source.is_char_boundary(end) {
        return None;
    }
    let text = cut(source, at, end);
    let bytes = text.as_bytes();
    proof! {
        assert(text.spec_bytes() =~= source.spec_bytes().subrange(at as int, end as int));
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
        if bytes@.len() > 0 && bytes@[0] < 0x80u8 {
            lemma_ascii_char(bytes@, 0);
        }
    }
    if bytes.is_empty() {
        return Some(ScalarText::whole(ScalarBuf::new(at, at)));
    }
    match form {
        Form::Block(Some(column)) if column > MAX_POS => None,
        Form::Block(parent) => read_block(text, at, parent),
        Form::Flow => {
            let content = match bytes[0] {
                b'"' => read_flow(text, at, 1, Style::Double)?,
                b'\'' => read_flow(text, at, 1, Style::Single)?,
                _ => read_flow(text, at, 0, Style::Plain)?,
            };
            Some(ScalarText::whole(content))
        }
    }
}

/// The value [`read`] gives, without its map: what a document's loader needs.
/// Most scalars are a run of one line, which is copied as it stands.
///
/// Proved: as [`read`].
#[must_use]
#[verus_spec(r =>
    ensures
        at <= end && is_char_boundary(source.spec_bytes(), at as int) && is_char_boundary(
            source.spec_bytes(),
            end as int,
        ) && form_ok(form) ==> match r {
            Some(text) => scalar_value(
                source.spec_bytes().subrange(at as int, end as int),
                form,
            ) == Some(encode_utf8(text@)),
            None => scalar_value(
                source.spec_bytes().subrange(at as int, end as int),
                form,
            ) is None,
        },
)]
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus specifies `as_bytes`, not `str::len`"
)]
#[expect(
    clippy::collapsible_if,
    reason = "Verus does not support a `let` in a longer condition"
)]
#[expect(
    clippy::manual_map,
    reason = "the match states each case to the proof, which `Option::map` hides"
)]
pub fn read_text(source: &str, at: usize, end: usize, form: Form) -> Option<String> {
    if matches!(form, Form::Flow)
        && at <= end
        && end <= source.as_bytes().len()
        && source.is_char_boundary(at)
        && source.is_char_boundary(end)
    {
        if let Some(run) = one_run(cut(source, at, end)) {
            return Some(run.to_owned());
        }
    }
    match read(source, at, end, form) {
        Some(text) => Some(text.into_text()),
        None => None,
    }
}

/// The value of the quoted or plain scalar `text`, when it is one run of it:
/// no line break, no escape and no `#`. `None` for any other.
#[verus_spec(r =>
    ensures
        r matches Some(run) ==> scalar_value(text.spec_bytes(), Form::Flow) == Some(
            run.spec_bytes(),
        ),
)]
fn one_run(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    proof_decl! { let ghost s = text.spec_bytes(); }
    if n == 0 {
        return None;
    }
    let quote = bytes[0];
    let (start, style) = match quote {
        b'"' => (1, Style::Double),
        b'\'' => (1, Style::Single),
        _ => (0, Style::Plain),
    };
    let mut end = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == s,
            n == s.len(),
            start <= end <= n,
            quote == s[0],
            forall|k: int| start <= k < end ==> run_byte(#[trigger] s[k], style),
            style is Double <==> quote == 34u8,
            style is Single <==> quote == 39u8,
        ensures
            end < n ==> !run_byte(s[end as int], style),
        decreases n - end,
    ))]
    while end < n {
        let c = bytes[end];
        let stops = match style {
            Style::Plain => c == b'#',
            _ => c == quote || (c == b'\\' && quote == b'"'),
        };
        if stops || c == b'\r' || c == b'\n' {
            break;
        }
        end += 1;
    }
    let whole = match style {
        // Its last byte is no blank: the tokenizer ends it there.
        Style::Plain => end == n && bytes[n - 1] != b' ' && bytes[n - 1] != b'\t',
        // The first quote closes it, unless a second one makes it a quote of the text.
        Style::Single => {
            end < n && bytes[end] == b'\'' && (end + 1 == n || bytes[end + 1] != b'\'')
        }
        Style::Double => end < n && bytes[end] == b'"',
    };
    if !whole {
        return None;
    }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(s);
        if start == 1 {
            lemma_ascii_char(s, 0);
        }
        if end < n {
            lemma_ascii_char(s, end as int);
        }
        lemma_run(s, start as int, end as int, style);
        match style {
            Style::Plain => lemma_flow_end(s, style),
            Style::Single => lemma_flow_single_quote(s, end as int),
            Style::Double => lemma_flow_double_quote(s, end as int),
        }
        assert(s.subrange(start as int, end as int) + Seq::<u8>::empty() =~= s.subrange(start as int, end as int));
    }
    Some(cut(text, start, end))
}

/// `text[from..to]` at the end of `buf`; `text` starts at source byte `at`.
#[verus_spec(r =>
    requires
        from <= to,
        is_char_boundary(text.spec_bytes(), from as int),
        is_char_boundary(text.spec_bytes(), to as int),
        to <= text.spec_bytes().len(),
        at + text.spec_bytes().len() <= usize::MAX,
    ensures
        r.bytes_view() =~= buf.bytes_view() + text.spec_bytes().subrange(from as int, to as int),
)]
fn push_run(buf: ScalarBuf, text: &str, at: usize, from: usize, to: usize) -> ScalarBuf {
    let run = cut(text, from, to);
    proof! {
        assert(run.spec_bytes() == encode_utf8(run@));
    }
    buf.push_str(run, at + from)
}

/// A line feed for each of the `count` lines of `bytes` from `from` on, on
/// the line's break; `bytes` start at source byte `at`.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
        at + bytes@.len() <= usize::MAX,
    ensures
        r.bytes_view() =~= buf.bytes_view() + line_feeds(count as nat),
)]
fn push_breaks(buf: ScalarBuf, bytes: &[u8], at: usize, from: usize, count: usize) -> ScalarBuf {
    proof_decl! { let ghost before = buf.bytes_view(); }
    let mut buf = buf;
    let mut from = from;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= count,
            from <= bytes@.len(),
            at + bytes@.len() <= usize::MAX,
            buf.bytes_view() =~= before + line_feeds(k as nat),
        decreases count - k,
    ))]
    while k < count {
        let (end, next) = next_line_in(bytes, from);
        buf = push_feed(buf, at + end);
        from = next;
        k += 1;
    }
    buf
}

/// A line feed at source byte `at`.
#[verus_spec(r => ensures r.bytes_view() =~= buf.bytes_view().push(10u8))]
fn push_feed(buf: ScalarBuf, at: usize) -> ScalarBuf {
    proof! { lemma_encode_ascii('\n'); }
    buf.push('\n', at)
}

/// The first byte from `from` on that is not a space or a tab.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        from <= r <= bytes@.len(),
        r == past_blanks(bytes@, from as int),
        r < bytes@.len() ==> !is_blank(bytes@[r as int]),
        forall|k: int| from <= k < r ==> is_blank(#[trigger] bytes@[k]),
)]
fn skip_blanks(bytes: &[u8], from: usize) -> usize {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= bytes@.len(),
            past_blanks(bytes@, from as int) == past_blanks(bytes@, at as int),
            forall|k: int| from <= k < at ==> is_blank(#[trigger] bytes@[k]),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() && (bytes[at] == b' ' || bytes[at] == b'\t') {
        at += 1;
    }
    at
}

/// The first byte from `from` on that is not a space.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        from <= r <= bytes@.len(),
        r == past_spaces(bytes@, from as int),
        r < bytes@.len() ==> bytes@[r as int] != 32u8,
        forall|k: int| from <= k < r ==> #[trigger] bytes@[k] == 32u8,
)]
fn skip_spaces(bytes: &[u8], from: usize) -> usize {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= bytes@.len(),
            past_spaces(bytes@, from as int) == past_spaces(bytes@, at as int),
            forall|k: int| from <= k < at ==> #[trigger] bytes@[k] == 32u8,
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() && bytes[at] == b' ' {
        at += 1;
    }
    at
}

/// From `from`, where a line starts: where the text goes on, past the empty
/// lines and the blanks that start its line, and how many lines are empty.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
        valid_utf8(bytes@),
        is_char_boundary(bytes@, from as int),
    ensures
        from <= r.0 <= bytes@.len(),
        r.1 <= r.0 - from,
        (r.0 as int, r.1 as nat) == past_empty_lines(bytes@, from as int),
        is_char_boundary(bytes@, r.0 as int),
)]
fn skip_empty_lines(bytes: &[u8], from: usize) -> (usize, usize) {
    let mut at = from;
    let mut empty: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= bytes@.len(),
            empty <= at - from,
            valid_utf8(bytes@),
            is_char_boundary(bytes@, at as int),
            past_empty_lines(bytes@, from as int) == ({
                let (next, more) = past_empty_lines(bytes@, at as int);
                (next, empty as nat + more)
            }),
        ensures
            past_empty_lines(bytes@, at as int) == (at as int, 0nat),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        match bytes[at] {
            b' ' | b'\t' => {
                proof! { lemma_ascii_char(bytes@, at as int); }
                at += 1;
            }
            b'\r' | b'\n' => {
                let (_, next) = next_line_in(bytes, at);
                proof! {
                    lemma_ascii_char(bytes@, at as int);
                    lemma_ascii_char(bytes@, next - 1);
                }
                empty += 1;
                at = next;
            }
            _ => break,
        }
    }
    (at, empty)
}

/// The scalar of `style` whose text starts at byte `start` of `text`, past
/// its opening quote; `text` starts at source byte `at`.
#[expect(clippy::too_many_lines, reason = "the loop carries its proof")]
#[verus_spec(r =>
    requires
        at + text.spec_bytes().len() <= usize::MAX,
        start <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
    ensures
        match r {
            Some(buf) => flow_text(text.spec_bytes(), start as int, style) == Some(
                buf.bytes_view(),
            ),
            None => flow_text(text.spec_bytes(), start as int, style) is None,
        },
)]
fn read_flow(text: &str, at: usize, start: usize, style: Style) -> Option<ScalarBuf> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    proof_decl! { let ghost s = text.spec_bytes(); }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(s);
    }
    let mut buf = ScalarBuf::new(at, at + n);
    // `from..i` is text not pushed yet.
    let mut from = start;
    let mut i = start;
    proof! {
        assert(buf.bytes_view() + s.subrange(from as int, i as int) =~= Seq::<u8>::empty());
        lemma_before_empty(flow_text(s, i as int, style));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == s,
            s == text.spec_bytes(),
            n == s.len(),
            valid_utf8(s),
            at + n <= usize::MAX,
            start <= from <= i <= n,
            is_char_boundary(s, from as int),
            is_char_boundary(s, n as int),
            flow_text(s, start as int, style) == before(
                buf.bytes_view() + s.subrange(from as int, i as int),
                flow_text(s, i as int, style),
            ),
        decreases n - i,
    ))]
    while i < n {
        let c = bytes[i];
        proof! {
            if c < 0x80u8 {
                lemma_ascii_char(s, i as int);
            }
        }
        proof_decl! { let ghost told = buf.bytes_view() + s.subrange(from as int, i as int); }
        match (c, style) {
            (b' ' | b'\t' | b'\r' | b'\n', _) => {
                let p = skip_blanks(bytes, i);
                if p < n && bytes[p] != b'\r' && bytes[p] != b'\n' {
                    // Blanks inside a line are text.
                    proof! {
                        lemma_blanks_are_text(s, i as int, p as int, style);
                        lemma_before_before(told, s.subrange(i as int, p as int), flow_text(s, p as int, style));
                        assert(told + s.subrange(i as int, p as int) =~= buf.bytes_view() + s.subrange(from as int, p as int));
                    }
                    i = p;
                    continue;
                }
                buf = push_run(buf, text, at, from, i);
                if p == n {
                    // Blanks end the text: a plain scalar's are not its own.
                    proof! { lemma_flow_blanks_end(s, i as int, style); }
                    return match style {
                        Style::Plain => Some(buf.finish(at + i)),
                        _ => None,
                    };
                }
                let (folded, next) = read_fold(buf, bytes, at, (i, p), style);
                buf = folded;
                if next == n {
                    return match style {
                        Style::Plain => Some(buf.finish(at + i)),
                        _ => None,
                    };
                }
                i = next;
                from = next;
                proof! { lemma_nothing_pending(buf.bytes_view(), s, i as int); }
            }
            (b'\'', Style::Single) => {
                proof! { lemma_flow_single_quote(s, i as int); }
                buf = push_run(buf, text, at, from, i);
                if i + 1 < n && bytes[i + 1] == b'\'' {
                    proof! {
                        lemma_ascii_char(s, i + 1);
                        lemma_encode_ascii('\'');
                    }
                    buf = buf.push_escape('\'', at + i, 2);
                    i += 2;
                    from = i;
                    proof! {
                        lemma_before_before(told, seq![39u8], flow_text(s, i as int, style));
                        assert(buf.bytes_view() + s.subrange(i as int, i as int) =~= told + seq![39u8]);
                    }
                } else {
                    proof! { assert(told + Seq::<u8>::empty() =~= told); }
                    return Some(buf.finish(at + i + 1));
                }
            }
            (b'#', Style::Plain)
                if i > 0 && matches!(bytes[i - 1], b' ' | b'\t' | b'\r' | b'\n') =>
            {
                proof! { lemma_flow_comment(s, i as int); }
                return None;
            }
            (b'"', Style::Double) => {
                buf = push_run(buf, text, at, from, i);
                proof! { lemma_flow_double_quote(s, i as int); }
                proof! { assert(told + Seq::<u8>::empty() =~= told); }
                return Some(buf.finish(at + i + 1));
            }
            (b'\\', Style::Double) => {
                buf = push_run(buf, text, at, from, i);
                let (read, next) = read_backslash(buf, bytes, at, i)?;
                buf = read;
                i = next;
                from = next;
                proof! { lemma_nothing_pending(buf.bytes_view(), s, i as int); }
            }
            _ => {
                proof! {
                    lemma_flow_byte(s, i as int, style);
                    lemma_before_before(told, seq![c], flow_text(s, i + 1, style));
                    assert(told + seq![c] =~= buf.bytes_view() + s.subrange(from as int, i + 1));
                }
                i += 1;
            }
        }
    }
    proof! { lemma_flow_end(s, style); }
    match style {
        Style::Plain => {
            proof! {
                let told = buf.bytes_view() + s.subrange(from as int, i as int);
                assert(told + Seq::<u8>::empty() =~= told);
            }
            Some(push_run(buf, text, at, from, n).finish(at + n))
        }
        _ => None,
    }
}

/// The line break at `p` of a flow scalar, the blanks before it from `i` on,
/// and the empty lines after it, at the end of `buf`; and where the text goes
/// on. At the end of the text the break is not the scalar's.
#[verus_spec(r =>
    requires
        at + bytes@.len() <= usize::MAX,
        valid_utf8(bytes@),
        span.0 <= span.1 < bytes@.len(),
        is_blank(bytes@[span.0 as int]) || is_break_byte(bytes@[span.0 as int]),
        past_blanks(bytes@, span.0 as int) == span.1,
        is_break_byte(bytes@[span.1 as int]),
    ensures
        span.1 < r.1 <= bytes@.len(),
        is_char_boundary(bytes@, r.1 as int),
        r.1 == bytes@.len() ==> r.0.bytes_view() == buf.bytes_view() && flow_text(
            bytes@,
            span.0 as int,
            style,
        ) == nothing_left(style),
        r.1 < bytes@.len() ==> before(
            buf.bytes_view(),
            flow_text(bytes@, span.0 as int, style),
        ) == before(r.0.bytes_view(), flow_text(bytes@, r.1 as int, style)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof reads `style`")
)]
fn read_fold(
    buf: ScalarBuf,
    bytes: &[u8],
    at: usize,
    span: (usize, usize),
    style: Style,
) -> (ScalarBuf, usize) {
    let p = span.1;
    let (_, below) = next_line_in(bytes, p);
    proof! {
        lemma_ascii_char(bytes@, p as int);
        lemma_ascii_char(bytes@, below - 1);
    }
    let (next, empty) = skip_empty_lines(bytes, below);
    proof! { lemma_flow_fold(bytes@, span.0 as int, p as int, style); }
    if next == bytes.len() {
        return (buf, next);
    }
    proof! {
        lemma_before_before(
            buf.bytes_view(),
            folded_break(empty as nat),
            flow_text(bytes@, next as int, style),
        );
        lemma_encode_ascii(' ');
    }
    // The line break is a space, or a line feed for each empty line after it.
    let buf = if empty == 0 {
        buf.push(' ', at + p)
    } else {
        push_breaks(buf, bytes, at, below, empty)
    };
    (buf, next)
}

/// The escape that starts at the `\` at `i`, at the end of `buf`, and where
/// the text goes on; `None` when it is not one.
#[verus_spec(r =>
    requires
        at + bytes@.len() <= usize::MAX,
        valid_utf8(bytes@),
        i < bytes@.len(),
        bytes@[i as int] == 92u8,
    ensures
        match r {
            None => flow_text(bytes@, i as int, Style::Double) is None,
            Some(p) => {
                &&& i < p.1 <= bytes@.len()
                &&& is_char_boundary(bytes@, p.1 as int)
                &&& before(buf.bytes_view(), flow_text(bytes@, i as int, Style::Double)) == before(
                    p.0.bytes_view(),
                    flow_text(bytes@, p.1 as int, Style::Double),
                )
            },
        },
)]
fn read_backslash(buf: ScalarBuf, bytes: &[u8], at: usize, i: usize) -> Option<(ScalarBuf, usize)> {
    proof! {
        lemma_flow_backslash(bytes@, i as int);
        is_char_boundary_start_end_of_seq(bytes@);
    }
    if i + 1 == bytes.len() {
        return None;
    }
    if bytes[i + 1] == b'\r' || bytes[i + 1] == b'\n' {
        // An escaped line break joins the lines with nothing.
        let (_, below) = next_line_in(bytes, i + 1);
        proof! {
            lemma_ascii_char(bytes@, i + 1);
            lemma_ascii_char(bytes@, below - 1);
        }
        let (next, empty) = skip_empty_lines(bytes, below);
        proof! {
            lemma_before_before(
                buf.bytes_view(),
                line_feeds(empty as nat),
                flow_text(bytes@, next as int, Style::Double),
            );
        }
        return Some((push_breaks(buf, bytes, at, below, empty), next));
    }
    let (decoded, len) = read_escape(bytes, i + 1)?;
    proof! {
        lemma_ascii_char(bytes@, i + len);
        lemma_before_before(
            buf.bytes_view(),
            encode_scalar(decoded as u32),
            flow_text(bytes@, i + 1 + len, Style::Double),
        );
    }
    Some((buf.push_escape(decoded, at + i, len + 1), i + len + 1))
}

/// The escape whose character after the `\` is at `at`: what it stands for,
/// and its length without the `\`.
#[verus_spec(r =>
    requires
        at < bytes@.len(),
    ensures
        r is None <==> escape(bytes@, at as int) is None,
        r matches Some(p) ==> {
            &&& escape(bytes@, at as int) == Some((p.0 as u32 as nat, p.1 as int))
            &&& 1 <= p.1 <= 9
            &&& at + p.1 <= bytes@.len()
            &&& bytes@[at + p.1 - 1] < 0x80u8
        },
)]
fn read_escape(bytes: &[u8], at: usize) -> Option<(char, usize)> {
    let (value, len) = match bytes[at] {
        b'0' => (0, 1),
        b'a' => (0x07, 1),
        b'b' => (0x08, 1),
        b't' | b'\t' => (0x09, 1),
        b'n' => (0x0a, 1),
        b'v' => (0x0b, 1),
        b'f' => (0x0c, 1),
        b'r' => (0x0d, 1),
        b'e' => (0x1b, 1),
        b' ' => (0x20, 1),
        b'"' => (0x22, 1),
        b'/' => (0x2f, 1),
        b'\\' => (0x5c, 1),
        b'N' => (0x85, 1),
        b'_' => (0xa0, 1),
        b'L' => (0x2028, 1),
        b'P' => (0x2029, 1),
        b'x' => (read_hex(bytes, at + 1, 2)?, 3),
        b'u' => (read_hex(bytes, at + 1, 4)?, 5),
        b'U' => (read_hex(bytes, at + 1, 8)?, 9),
        _ => return None,
    };
    let c = char::from_u32(value)?;
    Some((c, len))
}

/// The number `digits` (at most 8) hex digits from `at` on write.
#[verus_spec(r =>
    requires
        at <= bytes@.len(),
        1 <= digits <= 8,
    ensures
        r is None <==> hex_number(bytes@, at as int, digits as nat) is None,
        r matches Some(v) ==> {
            &&& hex_number(bytes@, at as int, digits as nat) == Some(v as nat)
            &&& at + digits <= bytes@.len()
            &&& bytes@[at + digits - 1] < 0x80u8
        },
)]
fn read_hex(bytes: &[u8], at: usize, digits: usize) -> Option<u32> {
    if digits > bytes.len() - at {
        proof! { lemma_hex_past_the_end(bytes@, at as int, digits as nat); }
        return None;
    }
    let mut value: u32 = 0;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= digits <= 8,
            at + digits <= bytes@.len(),
            hex_number(bytes@, at as int, k as nat) == Some(value as nat),
            value < power_of_16(k as nat),
            k > 0 ==> bytes@[at + k - 1] < 0x80u8,
        decreases digits - k,
    ))]
    while k < digits {
        proof! { lemma_power_of_16(k as nat); }
        let b = bytes[at + k];
        let digit = match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => {
                proof! { lemma_hex_stops(bytes@, at as int, (k + 1) as nat, digits as nat); }
                return None;
            }
        };
        value = value * 16 + u32::from(digit);
        k += 1;
    }
    Some(value)
}

/// The header of the block scalar `bytes` start with (at its `|` or `>`).
#[verus_spec(r =>
    requires
        bytes@.len() > 0,
    ensures
        match r {
            None => header(bytes@) is None,
            Some(h) => header(bytes@) == Some(h) && h.body <= bytes@.len() && (h.body
                == bytes@.len() || is_break_byte(bytes@[h.body - 1])) && h.body > 0 && (
            h.digit matches Some(d) ==> 1 <= d <= 9),
        },
)]
fn read_header(bytes: &[u8]) -> Option<Header> {
    let n = bytes.len();
    // The two indicators, in either order.
    let mut chomp = Chomp::Clip;
    let mut digit = None;
    let mut at = 1;
    if at < n && bytes[at] >= b'1' && bytes[at] <= b'9' {
        digit = Some((bytes[at] - b'0') as usize);
        at += 1;
    }
    if at < n && (bytes[at] == b'-' || bytes[at] == b'+') {
        chomp = if bytes[at] == b'-' {
            Chomp::Strip
        } else {
            Chomp::Keep
        };
        at += 1;
        if digit.is_none() && at < n && bytes[at] >= b'1' && bytes[at] <= b'9' {
            digit = Some((bytes[at] - b'0') as usize);
            at += 1;
        }
    }
    // Then nothing, or a comment after a blank.
    let rest = skip_blanks(bytes, at);
    let (end, body) = next_line_in(bytes, rest);
    proof! { lemma_line_end(bytes@, rest as int, end as int); }
    if rest < end && (rest == at || bytes[rest] != b'#') {
        return None;
    }
    Some(Header {
        folded: bytes[0] == b'>',
        chomp,
        digit,
        body,
    })
}

/// The spaces that start the first line from `from` on that has more than
/// spaces: 0 when none has.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        r == first_indent(bytes@, from as int),
        r <= bytes@.len(),
)]
fn read_first_indent(bytes: &[u8], from: usize) -> usize {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= bytes@.len(),
            first_indent(bytes@, from as int) == first_indent(bytes@, at as int),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        let text = skip_spaces(bytes, at);
        let (end, next) = next_line_in(bytes, text);
        proof! { lemma_line_end(bytes@, at as int, end as int); }
        if text < end {
            return text - at;
        }
        at = next;
    }
    0
}

/// The block scalar `text` starts with (at its `|` or `>`), held by the
/// block collection at column `parent`; `text` starts at source byte `at`.
#[expect(clippy::too_many_lines, reason = "the loop carries its proof")]
#[verus_spec(r =>
    requires
        at + text.spec_bytes().len() <= usize::MAX,
        text.spec_bytes().len() > 0,
        parent matches Some(column) ==> column <= MAX_POS,
    ensures
        reads(r, block_value(text.spec_bytes(), parent)),
)]
fn read_block(text: &str, at: usize, parent: Option<usize>) -> Option<ScalarText> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    proof_decl! { let ghost s = text.spec_bytes(); }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(s);
    }
    let header = read_header(bytes)?;
    // The column the content starts at, and the least one it may.
    let indent = match (header.digit, parent) {
        (Some(digit), None) => digit,
        (Some(digit), Some(column)) => column + digit,
        (None, None) => read_first_indent(bytes, header.body),
        (None, Some(column)) => {
            let first = read_first_indent(bytes, header.body);
            if first > column { first } else { column + 1 }
        }
    };
    proof! {
        assert(indent == content_indent(s, header, parent));
        if header.body < n {
            lemma_ascii_char(s, header.body - 1);
        }
    }
    let mut buf = ScalarBuf::new(at, at + n);
    let mut seen = Lines {
        last: None,
        last_break: 0,
        gap: header.body,
        empty: 0,
    };
    let mut i = header.body;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == s,
            s == text.spec_bytes(),
            n == s.len(),
            valid_utf8(s),
            at + n <= usize::MAX,
            block_value(s, parent) == Some(
                block_text(s, header.body as int, header, indent as int, None, 0),
            ),
            seen.gap <= i <= n,
            seen.empty < i,
            seen.last is Some ==> seen.last_break < n,
            is_char_boundary(s, i as int),
            is_char_boundary(s, n as int),
            block_text(s, header.body as int, header, indent as int, None, 0) =~= buf.bytes_view()
                + block_text(s, i as int, header, indent as int, seen.last, seen.empty as nat),
        ensures
            i == n || block_text(s, i as int, header, indent as int, seen.last, seen.empty as nat)
                == final_breaks(header, seen.last, seen.empty as nat),
        decreases n - i,
    ))]
    while i < n {
        let first = skip_spaces(bytes, i);
        let (end, next) = next_line_in(bytes, first);
        proof! {
            lemma_line_end(s, i as int, end as int);
            lemma_block_line(
                s,
                (i as int, first as int, end as int),
                header,
                indent as int,
                seen.last,
                seen.empty as nat,
            );
            if end < n {
                lemma_ascii_char(s, end as int);
                lemma_ascii_char(s, next - 1);
            }
        }
        let width = first - i;
        if first == end && (width <= indent || (seen.last.is_none() && header.digit.is_none())) {
            // An empty line; without its break, the end of the text.
            if end == n {
                break;
            }
            seen.empty += 1;
            i = next;
            continue;
        }
        if width < indent {
            break;
        }
        let from = i + indent;
        proof! {
            if indent > 0 {
                assert(s[from - 1] == 32u8);
                lemma_ascii_char(s, from - 1);
            }
        }
        let spaced = bytes[from] == b' ' || bytes[from] == b'\t';
        proof_decl! { let ghost told = buf.bytes_view(); }
        buf = push_between(buf, bytes, at, &header, &seen, spaced);
        buf = push_run(buf, text, at, from, end);
        proof! {
            let line = breaks_between(header, seen.last, spaced, seen.empty as nat)
                + s.subrange(from as int, end as int);
            assert(buf.bytes_view() =~= told + line);
            if end < n {
                let rest = block_text(s, next as int, header, indent as int, Some(spaced), 0);
                assert(told + (line + rest) =~= told + line + rest);
            }
        }
        if end == n {
            // The end of the text, not a line break, ends the last line.
            proof! {
                assert(buf.bytes_view() =~= block_text(s, header.body as int, header, indent as int, None, 0));
            }
            return Some(ScalarText::whole(buf.finish(at + n)));
        }
        seen = Lines {
            last: Some(spaced),
            last_break: end,
            gap: next,
            empty: 0,
        };
        i = next;
    }
    proof! {
        if i == n {
            lemma_block_end(s, header, indent as int, seen.last, seen.empty as nat);
        }
    }
    let breaks = kept_breaks(&header, &seen);
    Some(ScalarText {
        content: buf.finish(at + seen.gap),
        breaks,
    })
}

/// The line breaks between the content line before (`seen`) and the next
/// one, `spaced` when that starts with a blank.
#[verus_spec(r =>
    requires
        at + bytes@.len() <= usize::MAX,
        seen.gap <= bytes@.len(),
        seen.last is Some ==> seen.last_break < bytes@.len(),
    ensures
        r.bytes_view() =~= buf.bytes_view() + breaks_between(
            *header,
            seen.last,
            spaced,
            seen.empty as nat,
        ),
)]
fn push_between(
    buf: ScalarBuf,
    bytes: &[u8],
    at: usize,
    header: &Header,
    seen: &Lines,
    spaced: bool,
) -> ScalarBuf {
    match seen.last {
        None => push_breaks(buf, bytes, at, seen.gap, seen.empty),
        Some(false) if header.folded && !spaced => {
            if seen.empty == 0 {
                proof! { lemma_encode_ascii(' '); }
                buf.push(' ', at + seen.last_break)
            } else {
                push_breaks(buf, bytes, at, seen.gap, seen.empty)
            }
        }
        Some(_) => {
            let buf = push_feed(buf, at + seen.last_break);
            push_breaks(buf, bytes, at, seen.gap, seen.empty)
        }
    }
}

/// How many final line breaks chomping keeps after the lines `seen`.
#[verus_spec(r =>
    requires
        seen.empty < usize::MAX,
    ensures
        line_feeds(r as nat) == final_breaks(*header, seen.last, seen.empty as nat),
)]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus does not specify `usize::from(bool)`"
)]
fn kept_breaks(header: &Header, seen: &Lines) -> usize {
    let own = if seen.last.is_some() { 1 } else { 0 };
    let kept = match header.chomp {
        Chomp::Strip => 0,
        Chomp::Clip => own,
        Chomp::Keep => own + seen.empty,
    };
    proof! {
        assert(line_feeds(kept as nat) =~= final_breaks(*header, seen.last, seen.empty as nat));
    }
    kept
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A column a source has.
pub open spec fn form_ok(form: Form) -> bool {
    form matches Form::Block(Some(column)) ==> column <= MAX_POS
}

/// The reader's answer `r` is the reference's `value`: a text exactly when
/// there is one, and that text.
pub open spec fn reads(r: Option<ScalarText>, value: Option<Seq<u8>>) -> bool {
    match r {
        Some(text) => value == Some(text.value()),
        None => value is None,
    }
}

// ---- The reference: YAML 1.2.2, over a scalar's UTF-8 bytes ----
/// The value of the scalar `s` (from its first character to where the
/// tokenizer says it ends), as UTF-8 bytes; `None` when `s` is not one.
pub closed spec fn scalar_value(s: Seq<u8>, form: Form) -> Option<Seq<u8>> {
    if s.len() == 0 {
        // 7.2: a node with no content.
        Some(Seq::empty())
    } else {
        match form {
            Form::Block(parent) => block_value(s, parent),
            Form::Flow => if s[0] == 34u8 {
                flow_text(s, 1, Style::Double)
            } else if s[0] == 39u8 {
                flow_text(s, 1, Style::Single)
            } else {
                flow_text(s, 0, Style::Plain)
            },
        }
    }
}

/// `text`, then `rest`: nothing when there is no rest.
spec fn before(text: Seq<u8>, rest: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match rest {
        Some(rest) => Some(text + rest),
        None => None,
    }
}

/// 5.5 `s-white`: a space or a tab.
spec fn is_blank(b: u8) -> bool {
    b == 32u8 || b == 9u8
}

impl ScalarText {
    /// The value, as UTF-8 bytes.
    pub closed spec fn value(self) -> Seq<u8> {
        self.content.bytes_view() + line_feeds(self.breaks as nat)
    }
}

/// `n` line feeds: 5.4, every line break inside a scalar is read as one.
pub open spec fn line_feeds(n: nat) -> Seq<u8> {
    Seq::new(n, |k: int| 10u8)
}

/// 6.5 `b-l-folded`: a line break before `empty` empty lines is a space when
/// there is none, and dropped otherwise, a line feed for each of them.
spec fn folded_break(empty: nat) -> Seq<u8> {
    if empty == 0 {
        seq![32u8]
    } else {
        line_feeds(empty)
    }
}

/// The first byte from `i` on that is not a blank.
spec fn past_blanks(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && is_blank(s[i]) {
        past_blanks(s, i + 1)
    } else {
        i
    }
}

/// The first byte from `i` on that is not a space.
spec fn past_spaces(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && s[i] == 32u8 {
        past_spaces(s, i + 1)
    } else {
        i
    }
}

/// Where the line that holds byte `i` ends: at its line break, or at the end.
spec fn line_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && !is_break_byte(s[i]) {
        line_end(s, i + 1)
    } else {
        i
    }
}

/// 7.3 `s-flow-folded`: from the start `i` of a line, the first byte that is
/// text, past the empty lines and the blanks that start its own line, and
/// how many lines are empty.
spec fn past_empty_lines(s: Seq<u8>, i: int) -> (int, nat)
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        (i, 0)
    } else if is_blank(s[i]) {
        past_empty_lines(s, i + 1)
    } else if is_break_byte(s[i]) {
        let (next, empty) = past_empty_lines(s, i + line_break_len(s, i));
        (next, empty + 1)
    } else {
        (i, 0)
    }
}

/// What a flow scalar has once its text ends: a plain one is whole, and a
/// quote that never closes is not a scalar.
spec fn nothing_left(style: Style) -> Option<Seq<u8>> {
    if style is Plain {
        Some(Seq::empty())
    } else {
        None
    }
}

/// 6.6: a `#` at byte `i` starts a comment after a blank or a line break.
spec fn comment_at(s: Seq<u8>, i: int) -> bool {
    i > 0 && (is_blank(s[i - 1]) || is_break_byte(s[i - 1]))
}

/// 7.3: the text of a double-quoted (7.3.1), single-quoted (7.3.2) or plain
/// (7.3.3) scalar from byte `i` on: to its closing quote, or, for a plain
/// one, to the end of `s`.
#[verifier::opaque]
spec fn flow_text(s: Seq<u8>, i: int, style: Style) -> Option<Seq<u8>>
    decreases s.len() - i,
    via flow_text_decreases
{
    if i < 0 || i >= s.len() {
        nothing_left(style)
    } else if is_blank(s[i]) || is_break_byte(s[i]) {
        let p = past_blanks(s, i);
        if p >= s.len() {
            nothing_left(style)
        } else if is_break_byte(s[p]) {
            // The blanks that end a line are not text, and its break folds (6.5).
            let (next, empty) = past_empty_lines(s, p + line_break_len(s, p));
            if next >= s.len() {
                nothing_left(style)
            } else {
                before(folded_break(empty), flow_text(s, next, style))
            }
        } else {
            before(seq![s[i]], flow_text(s, i + 1, style))
        }
    } else if style is Single && s[i] == 39u8 {
        if i + 1 < s.len() && s[i + 1] == 39u8 {
            // 7.3.2 `c-quoted-quote`: `''` is one quote.
            before(seq![39u8], flow_text(s, i + 2, style))
        } else {
            Some(Seq::empty())
        }
    } else if style is Plain && s[i] == 35u8 && comment_at(s, i) {
        // 7.3.3 `ns-plain-char`: a comment is no part of a plain scalar.
        None
    } else if style is Double && s[i] == 34u8 {
        Some(Seq::empty())
    } else if style is Double && s[i] == 92u8 {
        if i + 1 < s.len() && is_break_byte(s[i + 1]) {
            // 7.3.1 `s-double-escaped`: an escaped line break is dropped, the blanks before
            // it kept; each empty line after it is a line feed.
            let (next, empty) = past_empty_lines(s, i + 1 + line_break_len(s, i + 1));
            before(line_feeds(empty), flow_text(s, next, style))
        } else {
            match escape(s, i + 1) {
                Some((value, len)) => before(
                    encode_scalar(value as u32),
                    flow_text(s, i + 1 + len, style),
                ),
                None => None,
            }
        }
    } else {
        before(seq![s[i]], flow_text(s, i + 1, style))
    }
}

/// 5.7: the character an escape stands for, `k` being the byte after its
/// `\`, and the escape's length from `k`.
spec fn escape(s: Seq<u8>, k: int) -> Option<(nat, int)> {
    if k < 0 || k >= s.len() {
        None
    } else if s[k] == 0x30u8 {  // 0: null
        Some((0, 1))
    } else if s[k] == 0x61u8 {  // a: bell
        Some((0x07, 1))
    } else if s[k] == 0x62u8 {  // b: backspace
        Some((0x08, 1))
    } else if s[k] == 0x74u8 || s[k] == 0x09u8 {  // t, or a tab: tab
        Some((0x09, 1))
    } else if s[k] == 0x6eu8 {  // n: line feed
        Some((0x0a, 1))
    } else if s[k] == 0x76u8 {  // v: vertical tab
        Some((0x0b, 1))
    } else if s[k] == 0x66u8 {  // f: form feed
        Some((0x0c, 1))
    } else if s[k] == 0x72u8 {  // r: carriage return
        Some((0x0d, 1))
    } else if s[k] == 0x65u8 {  // e: escape
        Some((0x1b, 1))
    } else if s[k] == 0x20u8 {  // space
        Some((0x20, 1))
    } else if s[k] == 0x22u8 {  // "
        Some((0x22, 1))
    } else if s[k] == 0x2fu8 {  // /
        Some((0x2f, 1))
    } else if s[k] == 0x5cu8 {  // \
        Some((0x5c, 1))
    } else if s[k] == 0x4eu8 {  // N: next line
        Some((0x85, 1))
    } else if s[k] == 0x5fu8 {  // _: non-breaking space
        Some((0xa0, 1))
    } else if s[k] == 0x4cu8 {  // L: line separator
        Some((0x2028, 1))
    } else if s[k] == 0x50u8 {  // P: paragraph separator
        Some((0x2029, 1))
    } else if s[k] == 0x78u8 {  // x: two digits
        hex_escape(s, k, 2)
    } else if s[k] == 0x75u8 {  // u: four digits
        hex_escape(s, k, 4)
    } else if s[k] == 0x55u8 {  // U: eight digits
        hex_escape(s, k, 8)
    } else {
        None
    }
}

/// The `digits` hex digits after byte `k`: the value of a character (not a
/// surrogate, at most `10FFFF`).
spec fn hex_escape(s: Seq<u8>, k: int, digits: nat) -> Option<(nat, int)> {
    match hex_number(s, k + 1, digits) {
        Some(value) if is_char_value(value) => Some((value, digits + 1 as int)),
        _ => None,
    }
}

/// The number `digits` hex digits from byte `k` on write; `None` when one of
/// them is not a digit.
spec fn hex_number(s: Seq<u8>, k: int, digits: nat) -> Option<nat>
    decreases digits,
{
    if digits == 0 {
        Some(0)
    } else {
        let last = k + digits - 1;
        match hex_number(s, k, (digits - 1) as nat) {
            Some(high) if 0 <= last < s.len() && hex_digit(s[last]) is Some => Some(
                high * 16 + hex_digit(s[last])->0 as nat,
            ),
            _ => None,
        }
    }
}

/// 8.1.1 `c-b-block-header`: `|` or `>`, an indentation indicator and a
/// chomping indicator in either order, each optional, then blanks and a
/// comment, which only a blank starts.
spec fn header(s: Seq<u8>) -> Option<Header> {
    let digit_at = |k: int| k < s.len() && 0x31u8 <= s[k] <= 0x39u8;
    let sign_at = |k: int| k < s.len() && (s[k] == 45u8 || s[k] == 43u8);
    let digit = |k: int| Some((s[k] - 0x30) as usize);
    let sign = |k: int|
        if s[k] == 45u8 {
            Chomp::Strip
        } else {
            Chomp::Keep
        };
    let (indicator, chomp, k) = if digit_at(1) && sign_at(2) {
        (digit(1), sign(2), 3int)
    } else if digit_at(1) {
        (digit(1), Chomp::Clip, 2int)
    } else if sign_at(1) && digit_at(2) {
        (digit(2), sign(1), 3int)
    } else if sign_at(1) {
        (None, sign(1), 2int)
    } else {
        (None, Chomp::Clip, 1int)
    };
    let rest = past_blanks(s, k);
    let end = line_end(s, rest);
    if rest == end || (rest > k && s[rest] == 35u8) {
        Some(
            Header {
                folded: s[0] == 62u8,
                chomp,
                digit: indicator,
                body: (end + line_break_len(s, end)) as usize,
            },
        )
    } else {
        None
    }
}

/// 8.1.1.1: the spaces of the first line from byte `i` on that is not only
/// spaces; 0 when there is none.
spec fn first_indent(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
    via first_indent_decreases
{
    let end = line_end(s, i);
    if i < 0 || i >= s.len() {
        0
    } else if past_spaces(s, i) < end {
        past_spaces(s, i) - i
    } else {
        first_indent(s, end + line_break_len(s, end))
    }
}

/// 8.1.1.1: the column a block scalar's content starts at. The indicator
/// counts from the column of the collection that holds the scalar, 0 for the
/// root; without one, the first line of text says it, and it is more than
/// the holder's.
spec fn content_indent(s: Seq<u8>, h: Header, parent: Option<usize>) -> int {
    let first = first_indent(s, h.body as int);
    match (h.digit, parent) {
        (Some(digit), None) => digit as int,
        (Some(digit), Some(column)) => column + digit,
        (None, None) => first,
        (None, Some(column)) => if first > column {
            first
        } else {
            column + 1
        },
    }
}

/// 8.1: the value of the block scalar `s`.
spec fn block_value(s: Seq<u8>, parent: Option<usize>) -> Option<Seq<u8>> {
    match header(s) {
        Some(h) => Some(block_text(s, h.body as int, h, content_indent(s, h, parent), None, 0)),
        None => None,
    }
}

/// 8.1.2 and 8.1.3: the text of a block scalar's lines from byte `i` on, `i`
/// the start of a line and `indent` the content's column. `last` is the
/// content line before them, whether it starts with a blank, and `empty` the
/// empty lines since.
#[verifier::opaque]
spec fn block_text(
    s: Seq<u8>,
    i: int,
    h: Header,
    indent: int,
    last: Option<bool>,
    empty: nat,
) -> Seq<u8>
    decreases s.len() - i,
    via block_text_decreases
{
    let end = line_end(s, i);
    let next = end + line_break_len(s, end);
    let spaces = past_spaces(s, i) - i;
    if i < 0 || i >= s.len() {
        final_breaks(h, last, empty)
    } else if i + spaces == end && (spaces <= indent || (last is None && h.digit is None)) {
        // 6.4 `l-empty`: no more than the indentation, then a line break. Before the first
        // line of text, whose indentation is not known yet, any number of spaces.
        if end == s.len() {
            final_breaks(h, last, empty)
        } else {
            block_text(s, next, h, indent, last, empty + 1)
        }
    } else if spaces < indent {
        // A line with less indentation is not the scalar's.
        final_breaks(h, last, empty)
    } else {
        let spaced = is_blank(s[i + indent]);
        let line = breaks_between(h, last, spaced, empty) + s.subrange(i + indent, end);
        if end == s.len() {
            // 8.1.1.2 `b-chomped-last`: the end of the text in place of the last line break,
            // which no chomping turns into one.
            line
        } else {
            line + block_text(s, next, h, indent, Some(spaced), 0)
        }
    }
}

/// 8.1.2, 8.1.3: what stands between the content line `last` and the next
/// one, `empty` empty lines between them. A folded scalar folds the break
/// (6.5) between two lines that do not start with a blank.
spec fn breaks_between(h: Header, last: Option<bool>, spaced: bool, empty: nat) -> Seq<u8> {
    match last {
        None => line_feeds(empty),
        Some(last_spaced) => if h.folded && !last_spaced && !spaced {
            folded_break(empty)
        } else {
            line_feeds(1 + empty)
        },
    }
}

/// 8.1.1.2: the line breaks chomping keeps after the last content line, which
/// ends in one, and `empty` empty lines.
spec fn final_breaks(h: Header, last: Option<bool>, empty: nat) -> Seq<u8> {
    let own = if last is Some {
        1nat
    } else {
        0
    };
    match h.chomp {
        Chomp::Strip => Seq::empty(),
        Chomp::Clip => line_feeds(own),
        Chomp::Keep => line_feeds(own + empty),
    }
}

// ---- Proofs ----
#[via_fn]
proof fn flow_text_decreases(s: Seq<u8>, i: int, style: Style) {
    if 0 <= i < s.len() {
        lemma_past_blanks(s, i);
        let p = past_blanks(s, i);
        lemma_past_empty_lines(s, p + line_break_len(s, p));
        lemma_past_empty_lines(s, i + 1 + line_break_len(s, i + 1));
    }
}

#[via_fn]
proof fn first_indent_decreases(s: Seq<u8>, i: int) {
    if 0 <= i < s.len() {
        lemma_line_end_after(s, i);
        lemma_past_spaces(s, i);
    }
}

#[via_fn]
proof fn block_text_decreases(
    s: Seq<u8>,
    i: int,
    h: Header,
    indent: int,
    last: Option<bool>,
    empty: nat,
) {
    if 0 <= i < s.len() {
        lemma_line_end_after(s, i);
    }
}

proof fn lemma_past_blanks(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= past_blanks(s, i) <= s.len(),
        past_blanks(s, i) < s.len() ==> !is_blank(s[past_blanks(s, i)]),
    decreases s.len() - i,
{
    if i < s.len() && is_blank(s[i]) {
        lemma_past_blanks(s, i + 1);
    }
}

proof fn lemma_past_spaces(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= past_spaces(s, i) <= s.len(),
    decreases s.len() - i,
{
    if i < s.len() && s[i] == 32u8 {
        lemma_past_spaces(s, i + 1);
    }
}

proof fn lemma_past_empty_lines(s: Seq<u8>, i: int)
    ensures
        i <= past_empty_lines(s, i).0,
        i <= s.len() ==> past_empty_lines(s, i).0 <= s.len(),
    decreases s.len() - i,
{
    if 0 <= i < s.len() {
        if is_blank(s[i]) {
            lemma_past_empty_lines(s, i + 1);
        } else if is_break_byte(s[i]) {
            lemma_past_empty_lines(s, i + line_break_len(s, i));
        }
    }
}

/// A line ends where it starts or after, inside the text.
proof fn lemma_line_end_after(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= line_end(s, i) <= s.len(),
        line_end(s, i) < s.len() ==> is_break_byte(s[line_end(s, i)]),
    decreases s.len() - i,
{
    if i < s.len() && !is_break_byte(s[i]) {
        lemma_line_end_after(s, i + 1);
    }
}

/// The first line break from `i` on is where the line ends.
proof fn lemma_line_end(s: Seq<u8>, i: int, end: int)
    requires
        0 <= i <= end <= s.len(),
        forall|k: int| i <= k < end ==> !is_break_byte(#[trigger] s[k]),
        end < s.len() ==> is_break_byte(s[end]),
    ensures
        line_end(s, i) == end,
    decreases end - i,
{
    if i < end {
        lemma_line_end(s, i + 1, end);
    }
}

proof fn lemma_before_empty(rest: Option<Seq<u8>>)
    ensures
        before(Seq::empty(), rest) == rest,
{
    if rest is Some {
        assert(Seq::<u8>::empty() + rest->0 =~= rest->0);
    }
}

proof fn lemma_before_before(a: Seq<u8>, b: Seq<u8>, rest: Option<Seq<u8>>)
    ensures
        before(a, before(b, rest)) == before(a + b, rest),
{
    if rest is Some {
        assert(a + (b + rest->0) =~= a + b + rest->0);
    }
}

// One step of `flow_text` each, so that the reader's loop reads no more of it than its arm needs.
proof fn lemma_flow_end(s: Seq<u8>, style: Style)
    ensures
        flow_text(s, s.len() as int, style) == nothing_left(style),
{
    reveal(flow_text);
}

proof fn lemma_flow_blanks_end(s: Seq<u8>, i: int, style: Style)
    requires
        0 <= i < s.len(),
        is_blank(s[i]) || is_break_byte(s[i]),
        past_blanks(s, i) >= s.len(),
    ensures
        flow_text(s, i, style) == nothing_left(style),
{
    reveal(flow_text);
}

proof fn lemma_flow_fold(s: Seq<u8>, i: int, p: int, style: Style)
    requires
        0 <= i <= p < s.len(),
        is_blank(s[i]) || is_break_byte(s[i]),
        past_blanks(s, i) == p,
        is_break_byte(s[p]),
    ensures
        flow_text(s, i, style) == ({
            let (next, empty) = past_empty_lines(s, p + line_break_len(s, p));
            if next >= s.len() {
                nothing_left(style)
            } else {
                before(folded_break(empty), flow_text(s, next, style))
            }
        }),
{
    reveal(flow_text);
}

proof fn lemma_flow_single_quote(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
        s[i] == 39u8,
    ensures
        flow_text(s, i, Style::Single) == if i + 1 < s.len() && s[i + 1] == 39u8 {
            before(seq![39u8], flow_text(s, i + 2, Style::Single))
        } else {
            Some(Seq::empty())
        },
{
    reveal(flow_text);
}

proof fn lemma_flow_double_quote(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
        s[i] == 34u8,
    ensures
        flow_text(s, i, Style::Double) == Some(Seq::<u8>::empty()),
{
    reveal(flow_text);
}

proof fn lemma_flow_backslash(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
        s[i] == 92u8,
    ensures
        flow_text(s, i, Style::Double) == if i + 1 < s.len() && is_break_byte(s[i + 1]) {
            let (next, empty) = past_empty_lines(s, i + 1 + line_break_len(s, i + 1));
            before(line_feeds(empty), flow_text(s, next, Style::Double))
        } else {
            match escape(s, i + 1) {
                Some((value, len)) => before(
                    encode_scalar(value as u32),
                    flow_text(s, i + 1 + len, Style::Double),
                ),
                None => None,
            }
        },
{
    reveal(flow_text);
}

proof fn lemma_flow_comment(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
        s[i] == 35u8,
        comment_at(s, i),
    ensures
        flow_text(s, i, Style::Plain) is None,
{
    reveal(flow_text);
}

/// A byte that is no blank, break, quote, `\` or comment of its style is itself.
proof fn lemma_flow_byte(s: Seq<u8>, i: int, style: Style)
    requires
        0 <= i < s.len(),
        !is_blank(s[i]) && !is_break_byte(s[i]),
        style is Single ==> s[i] != 39u8,
        style is Double ==> s[i] != 34u8 && s[i] != 92u8,
        style is Plain ==> s[i] != 35u8 || !comment_at(s, i),
    ensures
        flow_text(s, i, style) == before(seq![s[i]], flow_text(s, i + 1, style)),
{
    reveal(flow_text);
}

proof fn lemma_block_end(s: Seq<u8>, h: Header, indent: int, last: Option<bool>, empty: nat)
    ensures
        block_text(s, s.len() as int, h, indent, last, empty) == final_breaks(h, last, empty),
{
    reveal(block_text);
}

/// `block_text` over the line `i..end`, whose spaces end at `first`.
proof fn lemma_block_line(
    s: Seq<u8>,
    (i, first, end): (int, int, int),
    h: Header,
    indent: int,
    last: Option<bool>,
    empty: nat,
)
    requires
        0 <= i < s.len(),
        line_end(s, i) == end,
        past_spaces(s, i) == first,
    ensures
        block_text(s, i, h, indent, last, empty) == ({
            let next = end + line_break_len(s, end);
            if first == end && (first - i <= indent || (last is None && h.digit is None)) {
                if end == s.len() {
                    final_breaks(h, last, empty)
                } else {
                    block_text(s, next, h, indent, last, empty + 1)
                }
            } else if first - i < indent {
                final_breaks(h, last, empty)
            } else {
                let spaced = is_blank(s[i + indent]);
                let line = breaks_between(h, last, spaced, empty) + s.subrange(i + indent, end);
                if end == s.len() {
                    line
                } else {
                    line + block_text(s, next, h, indent, Some(spaced), 0)
                }
            }
        }),
{
    reveal(block_text);
}

/// Where a run starts, none of it is still to be pushed.
proof fn lemma_nothing_pending(told: Seq<u8>, s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        told + s.subrange(i, i) == told,
{
    assert(told + s.subrange(i, i) =~= told);
}

/// Blanks with text after them on their line are text.
proof fn lemma_blanks_are_text(s: Seq<u8>, i: int, p: int, style: Style)
    requires
        0 <= i <= p < s.len(),
        forall|k: int| i <= k < p ==> is_blank(#[trigger] s[k]),
        !is_blank(s[p]) && !is_break_byte(s[p]),
    ensures
        flow_text(s, i, style) == before(s.subrange(i, p), flow_text(s, p, style)),
        past_blanks(s, i) == p,
    decreases p - i,
{
    if i == p {
        assert(s.subrange(i, p) =~= Seq::<u8>::empty());
        lemma_before_empty(flow_text(s, p, style));
    } else {
        reveal(flow_text);
        lemma_blanks_are_text(s, i + 1, p, style);
        lemma_before_before(seq![s[i]], s.subrange(i + 1, p), flow_text(s, p, style));
        assert(seq![s[i]] + s.subrange(i + 1, p) =~= s.subrange(i, p));
    }
}

/// A byte `flow_text` gives as it stands wherever its line goes on after it.
spec fn run_byte(b: u8, style: Style) -> bool {
    &&& !is_break_byte(b)
    &&& style is Plain ==> b != 35u8
    &&& style is Single ==> b != 39u8
    &&& style is Double ==> b != 34u8 && b != 92u8
}

/// The blanks from `i` on end at `k` or before, `k` being no blank.
proof fn lemma_blanks_stop(s: Seq<u8>, i: int, k: int)
    requires
        0 <= i <= k < s.len(),
        !is_blank(s[k]),
    ensures
        i <= past_blanks(s, i) <= k,
    decreases k - i,
{
    if i < k && is_blank(s[i]) {
        lemma_blanks_stop(s, i + 1, k);
    }
}

/// The run `i..end`, which ends in text or at a quote, is text as it stands.
proof fn lemma_run(s: Seq<u8>, i: int, end: int, style: Style)
    requires
        0 <= i <= end <= s.len(),
        forall|k: int| i <= k < end ==> run_byte(#[trigger] s[k], style),
        end == s.len() ==> i == end || !is_blank(s[end - 1]),
        end < s.len() ==> !is_blank(s[end]) && !is_break_byte(s[end]),
    ensures
        flow_text(s, i, style) == before(s.subrange(i, end), flow_text(s, end, style)),
    decreases end - i,
{
    if i == end {
        assert(s.subrange(i, end) =~= Seq::<u8>::empty());
        lemma_before_empty(flow_text(s, end, style));
    } else {
        assert(run_byte(s[i], style));
        if is_blank(s[i]) {
            let stop = if end == s.len() {
                end - 1
            } else {
                end
            };
            lemma_blanks_stop(s, i, stop);
            lemma_past_blanks(s, i);
            let p = past_blanks(s, i);
            assert(p < end ==> run_byte(s[p], style));
            assert(flow_text(s, i, style) == before(seq![s[i]], flow_text(s, i + 1, style))) by {
                reveal(flow_text);
            }
        } else {
            lemma_flow_byte(s, i, style);
        }
        lemma_run(s, i + 1, end, style);
        lemma_before_before(seq![s[i]], s.subrange(i + 1, end), flow_text(s, end, style));
        assert(seq![s[i]] + s.subrange(i + 1, end) =~= s.subrange(i, end));
    }
}

/// An ASCII character's UTF-8 is its own byte.
proof fn lemma_encode_ascii(c: char)
    requires
        (c as u32) < 0x80,
    ensures
        encode_scalar(c as u32) =~= seq![c as u8],
{
    opentide_spec::lemma_encode_scalar(c);
}

/// `16` to the `k`.
spec fn power_of_16(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        16 * power_of_16((k - 1) as nat)
    }
}

proof fn lemma_power_of_16(k: nat)
    requires
        k < 8,
    ensures
        power_of_16(k + 1) == 16 * power_of_16(k),
        power_of_16(k + 1) <= 0x1_0000_0000,
{
    reveal_with_fuel(power_of_16, 9);
}

/// Digits that run past the end are no number.
proof fn lemma_hex_past_the_end(s: Seq<u8>, k: int, digits: nat)
    requires
        k + digits > s.len(),
        digits > 0,
    ensures
        hex_number(s, k, digits) is None,
{
}

/// A number whose first `some` characters are not one is none.
proof fn lemma_hex_stops(s: Seq<u8>, k: int, some: nat, digits: nat)
    requires
        some <= digits,
        hex_number(s, k, some) is None,
    ensures
        hex_number(s, k, digits) is None,
    decreases digits - some,
{
    if some < digits {
        lemma_hex_stops(s, k, some + 1, digits);
    }
}

} // verus!
