//! The value of a YAML scalar with a map from each byte of the value back to
//! the source, and the keys of a file that does not load.
//!
//! The keys of a file that loads are the loader's ([`crate::tide::yaml_keys`]).
//! For one it refuses, [`line_keys`] reads block-style YAML line by line:
//! nested mappings, block sequences and scalars, every mapping key with its
//! full path, list items by index. It skips flow collections (`[a, b]`,
//! `{a: 1}`) whole. Scalars decode as YAML 1.2 does:
//!
//! - block scalars of either style (`|` literal, `>` folded), with a
//!   chomping indicator (`-`, `+`) and an indentation indicator (`|2`) in
//!   either order;
//! - plain scalars, continued on more-indented lines;
//! - single- and double-quoted scalars, on one line or several, with their
//!   escapes.
//!
//! Line breaks a scalar folds into a space, and escapes, map to the source
//! byte they come from, so a position inside the value lands on the source
//! character that produced it.

use crate::tide::span_map::{QueryMap, ScalarBuf, host_end, query_text};
use crate::tide::yaml_keys::YamlKey;
use crate::tide::yaml_path::mapping_key;
use opentide_core::ByteSpan;
use std::borrow::Cow;

/// A scalar's value, and for each byte of it the source byte it comes from.
///
/// Made only by a decoder through its [`ScalarBuf`], whose map is proved well
/// formed (`span_map`): a byte for each byte of the text, never mapped before
/// an earlier one, inside the scalar, and the escapes in order, inside it.
#[derive(Debug)]
pub(crate) struct Scalar {
    buf: ScalarBuf,
    /// Whether the map leads to where the text is written, not to its key.
    placed: bool,
    /// The indentation a loaded block scalar was read under.
    indent: Option<usize>,
}

impl Scalar {
    /// The buffer of the scalar that starts at source byte `at`, `tail`
    /// being the source from there: the scalar ends at `at + tail.len()` at
    /// the latest (`ScalarBuf`'s limit), so its map, escapes and end are
    /// proved inside the source the decoder reads.
    fn new(at: usize, tail: &str) -> Self {
        Scalar {
            buf: ScalarBuf::new(at, at.saturating_add(tail.len())),
            placed: true,
            indent: None,
        }
    }

    /// `text`, a value whose place in the file is not known, on the token `key` at source byte
    /// `at`, its key.
    pub(crate) fn on_key(at: usize, key: &str, text: &str) -> Self {
        let mut scalar = Self::new(at, key);
        scalar.placed = false;
        let mut chars = text.trim_end_matches('\n').chars();
        if let Some(first) = chars.next() {
            scalar.push_escape(first, at, key.len());
        }
        for c in chars {
            scalar.push(c, at + key.len().saturating_sub(1));
        }
        scalar
    }

    /// Whether the map leads to where the text is written. False for a loaded value that does
    /// not read back in place: its text is right, and its place is its key.
    pub(crate) fn is_placed(&self) -> bool {
        self.placed
    }

    /// The indentation a loaded block scalar was read under: its key's column, or another for an
    /// alias, whose anchor another key holds. `None` for every other scalar.
    pub(crate) fn indent(&self) -> Option<usize> {
        self.indent
    }

    /// The decoded text.
    pub(crate) fn text(&self) -> &str {
        self.buf.text()
    }

    /// The decoded text, by value.
    pub(crate) fn into_text(self) -> String {
        self.buf.into_text()
    }

    /// The text, its map and its escapes, by value.
    pub(crate) fn into_parts(self) -> (String, Vec<usize>, Vec<ByteSpan>) {
        self.buf.into_parts()
    }

    /// `map()[i]` is the source byte of the text's byte `i`.
    pub(crate) fn map(&self) -> &[usize] {
        self.buf.map()
    }

    /// Where the scalar ends in the source: after the line break of a block
    /// scalar's last line, else after its last character; never past the
    /// end of the source it was read from (proved, `ScalarBuf::end`).
    pub(crate) fn end(&self) -> usize {
        self.buf.end()
    }

    /// The source text of each escape the value decodes, in source order:
    /// `map` puts the bytes of a decoded character on the escape's first
    /// bytes, so where the escape stops is only here ([`host_escape_end`]).
    pub(crate) fn escapes(&self) -> &[ByteSpan] {
        self.buf.escapes()
    }

    /// The query inside the text, once `lead` bytes at its start and `trail`
    /// at its end are cut off: its text and its map, cut from the same range
    /// ([`query_text`], proved: a map entry per byte of the text).
    pub(crate) fn query(&self, lead: usize, trail: usize) -> Option<(String, QueryMap)> {
        query_text(&self.buf, lead, trail)
    }

    /// The source byte right after what produced byte `i` of `text`.
    pub(crate) fn host_end(&self, i: usize) -> Option<usize> {
        host_end(self.map(), self.escapes(), i)
    }

    fn push(&mut self, c: char, at: usize) {
        self.buf = std::mem::take(&mut self.buf).push(c, at);
    }

    /// A decoded escape `len` bytes long at `at`: each byte of `c` maps onto
    /// the escape, the bytes past its end onto its last byte (`\L` decodes
    /// to three bytes from two), so no byte maps onto the next character.
    /// The escape's span is kept in `escapes`.
    fn push_escape(&mut self, c: char, at: usize, len: usize) {
        self.buf = std::mem::take(&mut self.buf).push_escape(c, at, len);
    }

    fn push_str(&mut self, s: &str, at: usize) {
        self.buf = std::mem::take(&mut self.buf).push_str(s, at);
    }

    /// Drops the last `count` characters (blanks a line break drops).
    fn pop(&mut self, count: usize) {
        for _ in 0..count {
            let (_, buf) = std::mem::take(&mut self.buf).pop();
            self.buf = buf;
        }
    }

    /// The scalar ends at source byte `end`, or after its last byte.
    fn finish(&mut self, end: usize) {
        self.buf = std::mem::take(&mut self.buf).finish(end);
    }
}

/// One source line: where it starts, its text without the line break, and
/// where the next line starts.
#[derive(Debug, Clone, Copy)]
struct Line<'a> {
    start: usize,
    text: &'a str,
    next: usize,
}

impl Line<'_> {
    fn indent(&self) -> usize {
        self.text.bytes().take_while(|b| *b == b' ').count()
    }

    /// The text after the indentation.
    fn body(&self) -> &str {
        self.text.trim_start_matches(' ')
    }

    /// Offset of the line break (or of the end of the source).
    fn break_at(&self) -> usize {
        self.start + self.text.len()
    }

    fn is_blank(&self) -> bool {
        self.text.trim_matches([' ', '\t']).is_empty()
    }
}

/// The lines of `text`, a suffix of the source that starts at byte `from`,
/// one at a time: a scalar reads the lines it spans and stops, so its cost
/// does not grow with the rest of the document (#3220).
fn lines_iter(text: &str, from: usize) -> impl Iterator<Item = Line<'_>> {
    // `\n`, `\r\n` and a lone `\r` end a line (YAML 1.2 5.4, LSP 3.17).
    let mut at = 0;
    std::iter::from_fn(move || {
        if at >= text.len() {
            return None;
        }
        let (end, next) = opentide_core::text::next_line(text, at);
        let line = Line {
            start: from + at,
            text: text.get(at..end).unwrap_or_default(),
            next: from + next,
        };
        at = next;
        Some(line)
    })
}

/// All the lines of `text`, a suffix of the source that starts at byte
/// `from`.
fn lines_from(text: &str, from: usize) -> Vec<Line<'_>> {
    lines_iter(text, from).collect()
}

/// Every mapping key in a block-style YAML document the loader refuses, in
/// source order, as far as its lines say.
pub(crate) fn line_keys(source: &str) -> Vec<YamlKey> {
    let lines = lines_from(source, 0);
    let mut stack: Vec<KeyFrame> = Vec::new();
    let mut out = Vec::new();
    // Lines indented more than this belong to the value before them.
    let mut owned_by: Option<usize> = None;
    for (index, line) in lines.iter().enumerate() {
        let indent = line.indent();
        let body = line.body();
        if line.is_blank() {
            continue;
        }
        if let Some(owner) = owned_by {
            if indent > owner {
                continue;
            }
            owned_by = None;
        }
        if body.starts_with('#') {
            continue;
        }
        if indent == 0 && is_document_marker(body) {
            stack.clear();
            continue;
        }
        // `- key: value` puts the key after the dash; each dash starts an item
        // of the list held by the nearest key left of it.
        let (column, content, dash) = strip_dashes(&mut stack, indent, body);
        if content.is_empty() || content.starts_with('#') {
            continue;
        }
        let Some((name, _, _, after)) = mapping_key(content) else {
            // A scalar list item (`- Host::Account`), maybe continued below.
            if let Some(dash) = dash {
                owned_by = Some(dash);
            }
            continue;
        };
        while stack.last().is_some_and(|frame| frame.column >= column) {
            stack.pop();
        }
        let path = key_path(&stack, &name);
        let key_start = line.start + column;
        let value = skip_properties(after.trim_start_matches([' ', '\t']));
        let value_at = line.start + line.text.len() - value.len();
        let scalar = match value.chars().next() {
            None | Some('#') => {
                // The value is on the lines below: a collection, or a scalar.
                match next_significant(&lines[index + 1..]) {
                    Some(next) if next.indent() > column && !opens_collection(next.body()) => {
                        owned_by = Some(column);
                        Some(next.start + next.indent())
                    }
                    _ => None,
                }
            }
            Some('[' | '{' | '*') => {
                owned_by = Some(column);
                None
            }
            Some(_) => {
                owned_by = Some(column);
                Some(value_at)
            }
        };
        if scalar.is_none() && owned_by.is_none() {
            stack.push(KeyFrame {
                column,
                name: name.clone(),
                items: None,
            });
        }
        out.push(YamlKey {
            path,
            key_start,
            column,
            scalar,
            item: false,
            loaded: None,
        });
    }
    out
}

/// A key whose value is a collection, open while the lines below nest in it.
struct KeyFrame {
    column: usize,
    name: String,
    /// Items of the list this key holds that have started.
    items: Option<usize>,
}

/// The column and text after the `-` markers that start `body`, and the
/// column of the last one. Each dash starts an item of the list held by the
/// nearest key left of it.
fn strip_dashes<'a>(
    stack: &mut Vec<KeyFrame>,
    indent: usize,
    body: &'a str,
) -> (usize, &'a str, Option<usize>) {
    let mut column = indent;
    let mut content = body;
    let mut dash = None;
    while let Some(rest) = content.strip_prefix('-') {
        if !(rest.is_empty() || rest.starts_with([' ', '\t'])) {
            break;
        }
        while stack.last().is_some_and(|frame| frame.column > column) {
            stack.pop();
        }
        if let Some(frame) = stack.last_mut() {
            frame.items = Some(frame.items.map_or(0, |n| n + 1));
        }
        dash = Some(column);
        let trimmed = rest.trim_start_matches([' ', '\t']);
        column += content.len() - trimmed.len();
        content = trimmed;
    }
    (column, content, dash)
}

/// The path of the key `name` under the open keys in `stack`.
fn key_path(stack: &[KeyFrame], name: &str) -> Vec<String> {
    let mut path = Vec::with_capacity(stack.len() * 2 + 1);
    for frame in stack {
        path.push(frame.name.clone());
        if let Some(item) = frame.items {
            path.push(item.to_string());
        }
    }
    path.push(name.to_string());
    path
}

fn is_document_marker(body: &str) -> bool {
    ["---", "..."]
        .iter()
        .any(|marker| body == *marker || body.starts_with(&format!("{marker} ")))
}

/// `value` without a leading tag (`!!str`) or anchor (`&a`).
fn skip_properties(mut value: &str) -> &str {
    while value.starts_with(['!', '&']) {
        value = value
            .split_once([' ', '\t'])
            .map_or("", |(_, rest)| rest)
            .trim_start_matches([' ', '\t']);
    }
    value
}

fn next_significant<'a>(lines: &[Line<'a>]) -> Option<Line<'a>> {
    lines
        .iter()
        .find(|line| !line.is_blank() && !line.body().starts_with('#'))
        .copied()
}

/// Whether a line opens a block collection: a list item or a mapping key.
fn opens_collection(body: &str) -> bool {
    body == "-" || body.starts_with("- ") || body.starts_with("-\t") || mapping_key(body).is_some()
}

/// The scalar starting at byte `at`, the value of a key in a mapping indented
/// `indent` columns. `None` when it is not a scalar or is not valid YAML.
pub(crate) fn scalar_at(source: &str, at: usize, indent: usize) -> Option<Scalar> {
    let tail = source.get(at..)?;
    match tail.chars().next()? {
        '|' | '>' => block_scalar(tail, at, indent),
        quote @ ('"' | '\'') => quoted_scalar(tail, at, quote),
        '[' | '{' | '*' | '#' => None,
        _ => plain_scalar(tail, at, Some(indent)),
    }
}

#[cfg(test)]
thread_local! {
    /// The bytes this thread's [`decode_loaded`] calls were given: the work count
    /// `the_places_of_a_file_are_read_in_one_pass` holds to its bound.
    pub(crate) static DECODED_BYTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The scalar written at `at..end`, whose value the loader read as `text`
/// (`None`: not known), held by a key at `column`. `None` when it does not
/// read as that text, the line breaks that end a block scalar aside.
pub(crate) fn decode_loaded(
    source: &str,
    (at, end): (usize, usize),
    text: Option<&str>,
    column: usize,
) -> Option<Scalar> {
    // No further than the parser's own end: a list of `|` in a flow collection would read the
    // rest of the file for each of them.
    let tail = source.get(at..end)?;
    #[cfg(test)]
    DECODED_BYTES.with(|bytes| bytes.set(bytes.get() + tail.len()));
    match tail.chars().next()? {
        '|' | '>' => {
            let text = text.map(|text| text.trim_end_matches('\n'));
            // Nothing is written: no line to read, under any indentation.
            if text == Some("") {
                return Some(Scalar::new(at, tail));
            }
            // Under the key's column; under the indentation its digit counts from; under none,
            // for an anchor held by a key further left than its alias's.
            [Some(column), explicit_indent(tail, text), Some(0)]
                .into_iter()
                .flatten()
                .find_map(|indent| {
                    let mut scalar = block_scalar(tail, at, indent)?;
                    scalar.indent = Some(indent);
                    text.is_none_or(|text| scalar.text() == text)
                        .then_some(scalar)
                })
                // Inside a flow collection the loader reads a `|` as text.
                .or_else(|| {
                    plain_scalar(tail, at, None).filter(|scalar| text == Some(scalar.text()))
                })
        }
        quote => {
            let scalar = if matches!(quote, '"' | '\'') {
                quoted_scalar(tail, at, quote)?
            } else {
                plain_scalar(tail, at, None)?
            };
            text.is_none_or(|text| scalar.text() == text)
                .then_some(scalar)
        }
    }
}

/// The indentation the digit of the header of a block scalar (`|2`) counts
/// from, given its value: the spaces of its first line that is not empty,
/// less those the value keeps and the digit.
fn explicit_indent(tail: &str, text: Option<&str>) -> Option<usize> {
    let mut lines = lines_iter(tail, 0);
    let (_, digit) = block_header(lines.next()?.text)?;
    // Up to there, an empty line of the value is a line of the source.
    let (index, kept) = text?
        .split('\n')
        .enumerate()
        .find(|(_, line)| !line.is_empty())?;
    let kept = kept.bytes().take_while(|b| *b == b' ').count();
    let written = lines.nth(index)?.indent();
    written.checked_sub(kept)?.checked_sub(digit? as usize)
}

/// The value of `key` as a string, for a scalar key: [`YamlKey::read`]'s text, without finding
/// where each byte of it is written when the loader has it.
pub(crate) fn scalar_text<'k>(source: &str, key: &'k YamlKey) -> Option<Cow<'k, str>> {
    match key.loaded_text(source) {
        Some(text) => Some(Cow::Borrowed(text)),
        None => key
            .read(source)
            .map(|scalar| Cow::Owned(scalar.into_text())),
    }
}

/// The style and the explicit indentation indicator of a block scalar's
/// `header` (`|` or `>`, then indicators, then at most a comment): whether it
/// folds, and the indicator's digit.
fn block_header(header: &str) -> Option<(bool, Option<u32>)> {
    // The indentation indicator and the chomping indicator, in either order.
    // Chomping only decides the value's trailing line breaks, which are left
    // out here: a scalar ends at its last line of text.
    let mut explicit = None;
    let mut chomping = false;
    let mut chars = header.chars();
    let folded = chars.next() == Some('>');
    for _ in 0..2 {
        let mut ahead = chars.clone();
        match ahead.next() {
            Some(d @ '1'..='9') if explicit.is_none() => explicit = d.to_digit(10),
            Some('-' | '+') if !chomping => chomping = true,
            _ => break,
        }
        chars = ahead;
    }
    let rest = chars.as_str();
    // Then nothing, or a comment after a blank.
    let comment = rest.trim_start_matches([' ', '\t']);
    if !(comment.is_empty() || (comment.starts_with('#') && comment.len() < rest.len())) {
        return None;
    }
    Some((folded, explicit))
}

/// The lines of a block scalar's `body`, which starts at byte `body_start`:
/// each with its text past the content indentation, `None` for an empty line.
fn block_rows<'a>(
    body: &'a str,
    body_start: usize,
    indent: usize,
    explicit: Option<u32>,
) -> Vec<(Line<'a>, Option<&'a str>)> {
    let mut content_indent = explicit.map(|d| indent + d as usize);
    let mut rows: Vec<(Line<'a>, Option<&'a str>)> = Vec::new();
    for line in lines_iter(body, body_start) {
        let line_indent = line.indent();
        let only_spaces = line.text.bytes().all(|b| b == b' ');
        match content_indent {
            None if only_spaces => {
                rows.push((line, None));
                continue;
            }
            None => {
                if line_indent <= indent {
                    break;
                }
                content_indent = Some(line_indent);
            }
            Some(_) => {}
        }
        let m = content_indent.unwrap_or(0);
        if only_spaces && line.text.len() <= m {
            rows.push((line, None));
            continue;
        }
        if line_indent < m {
            break;
        }
        #[expect(
            clippy::string_slice,
            reason = "`m` is at most `line_indent`, the count of the line's leading \
                      spaces: a char boundary"
        )]
        let text = &line.text[m..];
        rows.push((line, Some(text)));
    }
    rows
}

/// The block scalar `tail` starts with (at its `|` or `>`), `tail` being the
/// source from byte `at`.
fn block_scalar(tail: &str, at: usize, indent: usize) -> Option<Scalar> {
    let (header_len, body_off) = opentide_core::text::next_line(tail, 0);
    let (header, body) = (
        tail.get(..header_len).unwrap_or_default(),
        tail.get(body_off..).unwrap_or_default(),
    );
    let header_end = at + header.len();
    let source_len = at + tail.len();
    let (folded, explicit) = block_header(header)?;
    let body_start = at + body_off;
    let mut end = body_start;
    let mut rows = if header_end < source_len {
        block_rows(body, body_start, indent, explicit)
    } else {
        Vec::new()
    };
    while rows.last().is_some_and(|(_, text)| text.is_none()) {
        rows.pop();
    }
    let mut scalar = Scalar::new(at, tail);
    // The line break before the next content line, and the empty lines since.
    let mut pending: Option<usize> = None;
    let mut empties: Vec<usize> = Vec::new();
    let mut previous_spaced = true;
    for (line, text) in &rows {
        let Some(text) = text else {
            empties.push(line.break_at());
            continue;
        };
        let spaced = text.starts_with([' ', '\t']);
        match pending {
            None => {
                for at in &empties {
                    scalar.push('\n', *at);
                }
            }
            Some(at) if folded && !previous_spaced && !spaced => {
                if empties.is_empty() {
                    scalar.push(' ', at);
                } else {
                    for at in &empties {
                        scalar.push('\n', *at);
                    }
                }
            }
            Some(at) => {
                scalar.push('\n', at);
                for at in &empties {
                    scalar.push('\n', *at);
                }
            }
        }
        empties.clear();
        let text_at = line.start + (line.text.len() - text.len());
        scalar.push_str(text, text_at);
        pending = Some(line.break_at());
        previous_spaced = spaced;
        end = line.next;
    }
    scalar.finish(end);
    Some(scalar)
}

/// Where a plain scalar's line ends: before ` #` (a comment), and before
/// trailing blanks.
fn plain_line(text: &str) -> (&str, bool) {
    let mut cut = text.len();
    let mut comment = false;
    let bytes = text.as_bytes();
    for (i, b) in bytes.iter().enumerate() {
        if *b == b'#' && i > 0 && matches!(bytes[i - 1], b' ' | b'\t') {
            cut = i;
            comment = true;
            break;
        }
    }
    #[expect(
        clippy::string_slice,
        reason = "`cut` is the index of an ASCII `#` byte, or the text's length: a char boundary"
    )]
    let text = &text[..cut];
    (text.trim_end_matches([' ', '\t']), comment)
}

/// The plain scalar `tail` starts with, `tail` being the source from byte `at`.
/// A line indented no more than `indent` ends it; with `None`, `tail` is the
/// scalar and nothing after it.
fn plain_scalar(tail: &str, at: usize, indent: Option<usize>) -> Option<Scalar> {
    let mut lines = lines_iter(tail, at);
    let first = lines.next()?;
    let mut scalar = Scalar::new(at, tail);
    let (text, mut done) = plain_line(first.text);
    scalar.push_str(text, at);
    let mut pending = first.break_at();
    let mut empties = Vec::new();
    for line in lines {
        if done {
            break;
        }
        if line.is_blank() {
            empties.push(line.break_at());
            continue;
        }
        let line_indent = line.indent();
        let body = line.text.trim_start_matches([' ', '\t']);
        if indent.is_some_and(|indent| line_indent <= indent) || body.starts_with('#') {
            break;
        }
        let (text, comment) = plain_line(body);
        done = comment;
        fold_break(&mut scalar, pending, &empties);
        empties.clear();
        scalar.push_str(text, line.start + (line.text.len() - body.len()));
        pending = line.break_at();
    }
    let end = scalar.map().last().map_or(at, |b| b + 1);
    scalar.finish(end);
    Some(scalar)
}

/// A line break between two lines of a plain or quoted scalar: a space, or
/// one line feed per empty line between them.
fn fold_break(scalar: &mut Scalar, at: usize, empties: &[usize]) {
    if empties.is_empty() {
        scalar.push(' ', at);
    } else {
        for at in empties {
            scalar.push('\n', *at);
        }
    }
}

/// The quoted scalar `tail` starts with (at its opening quote), `tail` being
/// the source from byte `at`.
fn quoted_scalar(tail: &str, at: usize, quote: char) -> Option<Scalar> {
    let mut scalar = Scalar::new(at, tail);
    // The blanks that end the current line, which a line break drops.
    let mut blanks: usize = 0;
    let mut chars = tail
        .char_indices()
        .skip(1)
        .map(|(i, c)| (at + i, c))
        .peekable();
    while let Some((i, c)) = chars.next() {
        match c {
            c if c == quote => {
                if quote == '\'' && chars.peek().map(|(_, n)| *n) == Some('\'') {
                    chars.next();
                    // `''` is an escape of two bytes: a span that ends on
                    // its `'` ends after both (review of #3178, nit 2).
                    scalar.push_escape('\'', i, 2);
                    blanks = 0;
                    continue;
                }
                scalar.finish(i + 1);
                return Some(scalar);
            }
            '\r' | '\n' => {
                scalar.pop(std::mem::take(&mut blanks));
                if c == '\r' && chars.peek().map(|(_, n)| *n) == Some('\n') {
                    chars.next();
                }
                let empties = skip_folded_lines(&mut chars)?;
                fold_break(&mut scalar, i, &empties);
            }
            '\\' if quote == '"' => {
                let (_, e) = chars.next()?;
                if e == '\r' || e == '\n' {
                    // An escaped line break joins the lines with nothing.
                    if e == '\r' && chars.peek().map(|(_, n)| *n) == Some('\n') {
                        chars.next();
                    }
                    for at in skip_folded_lines(&mut chars)? {
                        scalar.push('\n', at);
                    }
                    blanks = 0;
                    continue;
                }
                let decoded = match e {
                    '0' => '\0',
                    'a' => '\u{7}',
                    'b' => '\u{8}',
                    't' | '\t' => '\t',
                    'n' => '\n',
                    'v' => '\u{b}',
                    'f' => '\u{c}',
                    'r' => '\r',
                    'e' => '\u{1b}',
                    ' ' => ' ',
                    '"' => '"',
                    '/' => '/',
                    '\\' => '\\',
                    'N' => '\u{85}',
                    '_' => '\u{a0}',
                    'L' => '\u{2028}',
                    'P' => '\u{2029}',
                    'x' => hex_escape(&mut chars, 2)?,
                    'u' => hex_escape(&mut chars, 4)?,
                    'U' => hex_escape(&mut chars, 8)?,
                    _ => return None,
                };
                // An escape maps onto its own text, from its backslash.
                let len = match e {
                    'x' => 4,
                    'u' => 6,
                    'U' => 10,
                    _ => 2,
                };
                scalar.push_escape(decoded, i, len);
                blanks = 0;
            }
            ' ' | '\t' => {
                blanks += 1;
                scalar.push(c, i);
            }
            _ => {
                scalar.push(c, i);
                blanks = 0;
            }
        }
    }
    // The quote never closes.
    None
}

/// After a line break inside a quoted scalar: skip the next lines' leading
/// blanks. Returns the line breaks of the empty lines skipped, and `None` at
/// the end of the source.
fn skip_folded_lines(
    chars: &mut std::iter::Peekable<impl Iterator<Item = (usize, char)>>,
) -> Option<Vec<usize>> {
    let mut empties = Vec::new();
    loop {
        let &(i, c) = chars.peek()?;
        match c {
            ' ' | '\t' => {
                chars.next();
            }
            '\r' => {
                chars.next();
                // `\r\n` is one break, counted at its `\n`; a lone `\r` is one.
                if chars.peek().map(|(_, n)| *n) != Some('\n') {
                    empties.push(i);
                }
            }
            '\n' => {
                empties.push(i);
                chars.next();
            }
            _ => return Some(empties),
        }
    }
}

fn hex_escape(
    chars: &mut std::iter::Peekable<impl Iterator<Item = (usize, char)>>,
    digits: usize,
) -> Option<char> {
    let text: String = (0..digits)
        .map(|_| chars.next().map(|(_, d)| d))
        .collect::<Option<_>>()?;
    char::from_u32(u32::from_str_radix(&text, 16).ok()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(source, path, value)`: each value is what PyYAML 6 loads at `path`.
    /// Trailing line breaks are compared without chomping, which a query
    /// does not read.
    const CASES: &[(&str, &str, &str)] = &[
        ("q: |\n  a\n   b\n\n  c\n", "q", "a\n b\n\nc\n"),
        ("q: |-\n  a\n  b\n\n\n", "q", "a\nb"),
        ("q: |+\n  a\n  b\n\n\nn: 1\n", "q", "a\nb\n\n\n"),
        ("q: >\n  a\n  b\n\n  c\n   d\n  e\n", "q", "a b\nc\n d\ne\n"),
        (
            "q: >-\n  SigninLogs\n  | take 1\n",
            "q",
            "SigninLogs | take 1",
        ),
        ("q: >+\n  a\n  b\n\n", "q", "a b\n\n"),
        ("q: >-\n  a\n\n\n  b\n", "q", "a\n\nb"),
        (
            "q: >\n  a\n    b\n  c\n\n    d\n\n  e\n",
            "q",
            "a\n  b\nc\n\n  d\n\ne\n",
        ),
        ("q: |2\n    a\n  b\n", "q", "  a\nb\n"),
        ("q: >1-\n   a\n  b\n c\n", "q", "  a\n b\nc"),
        ("q: |-2\n    a\n  b\n", "q", "  a\nb"),
        ("q: |\n\n  a\n  b\n", "q", "\na\nb\n"),
        ("q: | # note\n  a\n", "q", "a\n"),
        ("q: >-\n  a\n  b\nr: x\n", "q", "a b"),
        (
            "c:\n  s:\n    query: >-\n      SigninLogs\n      | where x == 1\n\n      | take 1\n    status: x\n",
            "c.s.query",
            "SigninLogs | where x == 1\n| take 1",
        ),
        (
            "s:\n  - p: a\n    query: >-\n      a\n      b\n  - p: b\n",
            "s.0.query",
            "a b",
        ),
        (
            "s:\n- query: |2\n     a\n    b\n  p: x\n",
            "s.0.query",
            " a\nb\n",
        ),
        ("q: a | where b\n", "q", "a | where b"),
        ("q: a | b # note\n", "q", "a | b"),
        ("q: a\n  | b\n\n  | c\nr: 1\n", "q", "a | b\n| c"),
        ("q:\n  a\n  | b\n", "q", "a | b"),
        ("q: a#b\n", "q", "a#b"),
        ("q: 'it''s a'\n", "q", "it's a"),
        ("q: 'a\n  b\n\n  c  '\n", "q", "a b\nc  "),
        (
            "q: \"a\\tb\\n\\\"c\\\" \\\\ \\x41\\u00e9\"\n",
            "q",
            "a\tb\n\"c\" \\ Aé",
        ),
        (
            "q: \"SecurityEvent\\n| where EventID == 4688\\n| take 1\\n\"\n",
            "q",
            "SecurityEvent\n| where EventID == 4688\n| take 1\n",
        ),
        ("q: \"a  \n    b\n\n    c\"\n", "q", "a b\nc"),
        ("q: \"a \\\n    b\"\n", "q", "a b"),
        ("q: \"a\\Lb\\P\"\n", "q", "a\u{2028}b\u{2029}"),
        ("q:\n  \"a\n  b\"\n", "q", "a b"),
        ("q: !!str |\n  a\n", "q", "a\n"),
        ("q: |\r\n  a\r\n  b\r\n", "q", "a\nb\n"),
        ("q: >-\r\n  a\r\n  b\r\n\r\n  c\r\n", "q", "a b\nc"),
        ("q: a\r\n  b\r\n", "q", "a b"),
        ("q: >-\n  é\n  🔥 x\n", "q", "é 🔥 x"),
    ];

    fn value_at(source: &str, path: &str) -> Option<Scalar> {
        let key = line_keys(source)
            .into_iter()
            .find(|key| key.path.join(".") == path)?;
        scalar_at(source, key.scalar?, key.column)
    }

    /// A plain scalar whose last byte is source byte 0 ends after it, at 1: the end is the last
    /// mapped byte plus one, which a `-` would underflow.
    #[test]
    fn a_plain_scalar_at_the_start_of_the_source_ends_after_its_last_byte() {
        let scalar = plain_scalar("x\n", 0, Some(0)).unwrap();
        assert_eq!(scalar.text(), "x");
        assert_eq!(scalar.end(), 1);
        let later = plain_scalar("ab\n", 0, Some(0)).unwrap();
        assert_eq!((later.text(), later.end()), ("ab", 2));
    }

    /// A quoted scalar keeps the source text of each escape it decodes, in order: what tells
    /// where an escape stops, since the decoded character maps onto its first bytes.
    #[test]
    fn a_double_quoted_scalar_keeps_the_span_of_each_escape() {
        let source = "q: \"a\\tb\\x41c\"\n";
        let scalar = value_at(source, "q").unwrap();
        assert_eq!(scalar.text(), "a\tbAc");
        let tab = source.find("\\t").unwrap();
        let hex = source.find("\\x").unwrap();
        assert_eq!(
            scalar.escapes(),
            [ByteSpan::new(tab, tab + 2), ByteSpan::new(hex, hex + 4)]
        );
        // Text bytes read back to the end of the escape that made them.
        assert_eq!(scalar.host_end(1), Some(tab + 2));
        assert_eq!(scalar.host_end(3), Some(hex + 4));
        assert_eq!(scalar.host_end(4), Some(hex + 5));
        // No escape, none kept.
        assert!(value_at("q: \"abc\"\n", "q").unwrap().escapes().is_empty());
        assert!(value_at("q: abc\n", "q").unwrap().escapes().is_empty());
    }

    #[test]
    fn scalars_decode_as_yaml_loads_them() {
        for (source, path, expected) in CASES {
            let repairs = crate::tide::repair::thread_repairs();
            let scalar = value_at(source, path).unwrap_or_else(|| panic!("{source:?}"));
            // The decoder pushed in source order and inside the scalar: the
            // buffer moved nothing (a moved position is mended, not failed,
            // so this is where a decoder's bug shows).
            assert_eq!(
                crate::tide::repair::thread_repairs(),
                repairs,
                "a repair: {source:?}"
            );
            assert_eq!(
                scalar.text().trim_end_matches('\n'),
                expected.trim_end_matches('\n'),
                "{source:?}"
            );
            assert_eq!(scalar.map().len(), scalar.text().len(), "{source:?}");
            // The map runs forward; only the bytes of one character longer
            // than its escape (`\L`) share a source byte.
            assert!(
                (1..scalar.map().len()).all(|i| scalar.map()[i - 1] < scalar.map()[i]
                    || (scalar.map()[i - 1] == scalar.map()[i]
                        && !scalar.text().is_char_boundary(i))),
                "the map runs forward: {source:?} {:?}",
                scalar.map()
            );
            // Every character the source spells out maps onto itself.
            for (i, c) in scalar.text().char_indices() {
                let from = source
                    .get(scalar.map()[i]..)
                    .unwrap()
                    .chars()
                    .next()
                    .unwrap();
                if !matches!(c, ' ' | '\n') && from != '\\' {
                    assert_eq!(from, c, "{source:?} at {i}");
                }
            }
            assert!(scalar.end() <= source.len(), "{source:?}");
        }
    }

    /// #1946: headers, tags, comments and quotes among multi-byte text.
    #[test]
    fn scalars_read_multi_byte_text_around_their_markers() {
        let value = |source: &str| {
            let at = source.find(": ").unwrap() + 2;
            let key = line_keys(source).into_iter().next().unwrap();
            assert_eq!(key.scalar, Some(at), "{source:?}");
            scalar_at(source, at, 0).map(Scalar::into_text)
        };
        assert_eq!(value("k: |2- # é😀\n   é😀\n").as_deref(), Some(" é😀"));
        assert_eq!(value("k: >+ é\n  é😀\n").as_deref(), None);
        assert_eq!(value("k: \"é😀\\u00e9\"\n").as_deref(), Some("é😀é"));
        assert_eq!(value("k: 'é''😀'\n").as_deref(), Some("é'😀"));
        assert_eq!(value("k: é😀 # é\n").as_deref(), Some("é😀"));
        assert_eq!(
            value("k: é#😀\n  suite é\n").as_deref(),
            Some("é#😀 suite é")
        );
        let source = "k: !é😀 &ancre é😀\n";
        let key = line_keys(source).into_iter().next().unwrap();
        assert_eq!(scalar_text(source, &key).as_deref(), Some("é😀"));
        assert_eq!(key.tail(source), source);
    }

    /// #3378: `\n`, `\r\n` and a lone `\r` end the lines of every scalar style
    /// alike (YAML 1.2 5.4): the value is the same, and so are its mapped
    /// positions once the longer break is allowed for.
    #[test]
    fn scalars_read_lines_ended_by_a_lone_cr() {
        for (source, path, expected) in CASES {
            // Sources that spell a `\r` themselves are the cases above.
            if source.contains('\r') {
                continue;
            }
            let want = value_at(source, path).unwrap_or_else(|| panic!("{source:?}"));
            for break_ in ["\r\n", "\r"] {
                let text = source.replace('\n', break_);
                let got = value_at(&text, path).unwrap_or_else(|| panic!("{break_:?} {source:?}"));
                assert_eq!(got.text(), want.text(), "{break_:?} {source:?}");
                assert_eq!(
                    got.text().trim_end_matches('\n'),
                    expected.trim_end_matches('\n'),
                    "{break_:?} {source:?}"
                );
                // Each mapped byte is on the same line and column.
                let place = |text: &str, mut at: usize| {
                    while !text.is_char_boundary(at) {
                        at -= 1;
                    }
                    // A position between a `\r` and its `\n` is the break's.
                    let at = if text.get(..at).is_some_and(|t| t.ends_with('\r'))
                        && text.get(at..).is_some_and(|t| t.starts_with('\n'))
                    {
                        at - 1
                    } else {
                        at
                    };
                    let before = text.get(..at).unwrap();
                    let lines = opentide_core::text::lines(before).count()
                        + usize::from(before.ends_with(['\n', '\r']));
                    let line_start = before.rfind(['\n', '\r']).map_or(0, |i| i + 1);
                    (lines, at - line_start)
                };
                for (g, w) in got.map().iter().zip(want.map()) {
                    assert_eq!(place(&text, *g), place(source, *w), "{break_:?} {source:?}");
                }
                assert_eq!(
                    line_keys(&text).len(),
                    line_keys(source).len(),
                    "{break_:?} {source:?}"
                );
            }
        }
    }

    /// #3378: a block scalar's header ends at a lone `\r`, and its folding
    /// is YAML's: a blank line is a line feed, a more-indented line keeps
    /// its breaks.
    #[test]
    fn a_block_scalar_folds_on_lone_cr_as_yaml_does() {
        let cases = [
            ("q: >-\r  a\r  b\r\r  c\r", "a b\nc"),
            ("q: >\r  a\r   b\r  c\r", "a\n b\nc\n"),
            ("q: |\r  a\r\r  b\rr: 1\r", "a\n\nb\n"),
            ("q: |2\r     a\r    b\r", "   a\n  b\n"),
        ];
        for (source, expected) in cases {
            let got = value_at(source, "q").unwrap().into_text();
            assert_eq!(got.trim_end_matches('\n'), expected.trim_end_matches('\n'));
        }
        assert_eq!(value_at("q: |\rr: 1\r", "r").unwrap().text(), "1");
    }

    /// #3378: empty lines inside a quoted scalar, ended by a lone `\r`, are
    /// line feeds: `\r\n` counts one, a lone `\r` counts one.
    #[test]
    fn empty_lines_in_a_quoted_scalar_count_once_whatever_ends_them() {
        for break_ in ["\n", "\r\n", "\r"] {
            let source = "q: \"a\n\n\n    b\"\n".replace('\n', break_);
            assert_eq!(
                value_at(&source, "q").unwrap().text(),
                "a\n\nb",
                "{break_:?}"
            );
        }
    }
}
