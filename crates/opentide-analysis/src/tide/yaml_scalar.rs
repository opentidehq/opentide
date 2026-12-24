//! The value of a YAML scalar with a map from each byte of the value back to
//! the source, and the keys of a file that does not load.
//!
//! What a scalar says is read by the workspace's one reader
//! ([`opentide_core::node::scalar`], proved equal to a reference written from
//! YAML 1.2.2), which the loader takes a file's values from too. This module
//! finds where a scalar is, and hands its text and its map on.
//!
//! The keys of a file that loads are the loader's ([`crate::tide::yaml_keys`]).
//! For one it refuses, [`line_keys`] reads block-style YAML line by line:
//! nested mappings, block sequences and scalars, every mapping key with its
//! full path, list items by index. It skips flow collections (`[a, b]`,
//! `{a: 1}`) whole.
//!
//! Line breaks a scalar folds into a space, and escapes, map to the source
//! byte they come from, so a position inside the value lands on the source
//! character that produced it.

use crate::tide::span_map::{QueryMap, ScalarBuf, host_end, query_text};
use crate::tide::yaml_keys::YamlKey;
use crate::tide::yaml_path::mapping_key;
use opentide_core::ByteSpan;
use opentide_core::node::scalar::{Form, read};
use std::borrow::Cow;

/// A scalar's value, and for each byte of it the source byte it comes from: what the one reader
/// of the workspace ([`opentide_core::node::scalar`]) says, which the loader takes a file's
/// values from too.
///
/// The map is proved well formed ([`ScalarBuf`]): a byte for each byte of the text, never mapped
/// before an earlier one, inside the scalar, and the escapes in order, inside it.
#[derive(Debug)]
pub(crate) struct Scalar {
    /// The text without the line breaks that end a block scalar, which a query does without.
    buf: ScalarBuf,
    /// How many of these line breaks chomping keeps.
    breaks: usize,
    /// Where the scalar starts.
    at: usize,
    /// Whether the map leads to where the text is written, not to its key.
    placed: bool,
    /// The column the indentation of a block scalar counts from.
    indent: Option<usize>,
}

impl Scalar {
    /// The scalar written at `at..end`, as `form` says; `None` when none is.
    fn read(source: &str, (at, end): (usize, usize), form: Form) -> Option<Self> {
        let (buf, breaks) = read(source, at, end, form)?.into_parts();
        Some(Scalar {
            buf,
            breaks,
            at,
            placed: true,
            indent: match form {
                Form::Block(column) => Some(column.unwrap_or(0)),
                Form::Flow => None,
            },
        })
    }

    /// `text`, a value whose place in the file is not known, on the token `key` at source byte
    /// `at`, its key.
    pub(crate) fn on_key(at: usize, key: &str, text: &str) -> Self {
        let mut buf = ScalarBuf::new(at, at.saturating_add(key.len()));
        let content = text.trim_end_matches('\n');
        let mut chars = content.chars();
        if let Some(first) = chars.next() {
            buf = buf.push_escape(first, at, key.len());
        }
        for c in chars {
            buf = buf.push(c, at + key.len().saturating_sub(1));
        }
        Scalar {
            buf,
            breaks: text.len() - content.len(),
            at,
            placed: false,
            indent: None,
        }
    }

    /// Whether the map leads to where the text is written. False for a loaded value that does
    /// not read back in place: its text is right, and its place is its key.
    pub(crate) fn is_placed(&self) -> bool {
        self.placed
    }

    /// The column the indentation of a block scalar counts from: that of the mapping or the
    /// sequence that holds it (an alias's is its anchor's). `None` for every other scalar.
    pub(crate) fn indent(&self) -> Option<usize> {
        self.indent
    }

    /// The decoded text, without the line breaks that end a block scalar.
    pub(crate) fn text(&self) -> &str {
        self.buf.text()
    }

    /// Whether `value` is the whole value, with the line breaks that end a block scalar.
    fn is_value(&self, value: &str) -> bool {
        value.strip_prefix(self.text()).is_some_and(|breaks| {
            breaks.len() == self.breaks && breaks.bytes().all(|byte| byte == b'\n')
        })
    }

    /// The decoded text ([`Self::text`]), by value.
    pub(crate) fn into_text(self) -> String {
        self.buf.into_text()
    }

    /// The text, its map and its escapes, by value.
    pub(crate) fn into_parts(self) -> (String, Vec<usize>, Vec<ByteSpan>) {
        self.buf.into_parts()
    }

    /// The whole value as deploy has it, with the line breaks that end a block scalar, and its
    /// map: those line breaks are at the last byte of the text.
    pub(crate) fn into_deployed(self) -> (String, Vec<usize>) {
        let (mut text, mut map, _) = self.buf.into_parts();
        let last = map.last().copied().unwrap_or(self.at);
        text.extend(std::iter::repeat_n('\n', self.breaks));
        map.resize(text.len(), last);
        (text, map)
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
    ///
    /// [`host_escape_end`]: crate::tide::span_map::host_escape_end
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
}

/// One source line: where it starts, and its text without the line break.
#[derive(Debug, Clone, Copy)]
struct Line<'a> {
    start: usize,
    text: &'a str,
}

impl Line<'_> {
    fn indent(&self) -> usize {
        self.text.bytes().take_while(|b| *b == b' ').count()
    }

    /// The text after the indentation.
    fn body(&self) -> &str {
        self.text.trim_start_matches(' ')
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
/// `indent` columns, in a file that does not load. `None` when it is not a
/// scalar or is not valid YAML.
pub(crate) fn scalar_at(source: &str, at: usize, indent: usize) -> Option<Scalar> {
    let tail = source.get(at..)?;
    // No parser says where it ends: a block scalar and a quoted one end where the reader finds
    // that they do.
    let (end, form) = match tail.chars().next()? {
        '|' | '>' => (source.len(), Form::Block(Some(indent))),
        '"' | '\'' => (source.len(), Form::Flow),
        '[' | '{' | '*' | '#' => return None,
        _ => (plain_end(tail, at, indent), Form::Flow),
    };
    Scalar::read(source, (at, end), form)
}

#[cfg(test)]
thread_local! {
    /// The bytes this thread's [`decode_loaded`] calls were given: the work count
    /// `the_places_of_a_file_are_read_in_one_pass` holds to its bound.
    pub(crate) static DECODED_BYTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The scalar written at `at..end` as `form` says, whose value the loader read as `text`
/// (`None`: not known). `None` when it does not read as that text: never in the file it was
/// loaded from, which the loader read with the same reader and the same arguments.
pub(crate) fn decode_loaded(
    source: &str,
    (at, end): (usize, usize),
    form: Form,
    text: Option<&str>,
) -> Option<Scalar> {
    #[cfg(test)]
    DECODED_BYTES.with(|bytes| bytes.set(bytes.get() + end.saturating_sub(at)));
    Scalar::read(source, (at, end), form)
        .filter(|scalar| text.is_none_or(|text| scalar.is_value(text)))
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

/// Where the plain scalar ends that `tail` starts with, `tail` being the source from byte `at`:
/// before a comment, and before a line indented no more than `indent`.
fn plain_end(tail: &str, at: usize, indent: usize) -> usize {
    let mut end = at;
    for (index, line) in lines_iter(tail, at).enumerate() {
        let body = line.text.trim_start_matches([' ', '\t']);
        if index > 0 && !line.is_blank() && (line.indent() <= indent || body.starts_with('#')) {
            break;
        }
        let (text, comment) = plain_line(line.text);
        if !line.is_blank() {
            end = line.start + text.len();
        }
        if comment {
            break;
        }
    }
    end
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

    /// In a file that does not load, a scalar says what the loader would read once it does
    /// (#4757): a `|+` block of empty lines keeps them, an escape has only hex digits, and a
    /// comment ends a plain scalar.
    #[test]
    fn a_scalar_of_a_file_that_does_not_load_reads_as_the_loader_does() {
        let deployed = |source: &str| {
            assert!(opentide_core::node::load(source).is_err(), "{source:?}");
            value_at(source, "q").map(|scalar| scalar.into_deployed().0)
        };
        assert_eq!(deployed("q: |+\n\n\nz: [\n").as_deref(), Some("\n\n"));
        assert_eq!(deployed("q: |\n\n\nz: [\n").as_deref(), Some(""));
        assert_eq!(deployed("q: |+\n  a\n\nz: [\n").as_deref(), Some("a\n\n"));
        assert_eq!(deployed("q: \"\\x41\"\nz: [\n").as_deref(), Some("A"));
        assert_eq!(deployed("q: \"\\x+1\"\nz: [\n"), None);
        assert_eq!(deployed("q: \"a\nz: [\n"), None);
        assert_eq!(deployed("q: a\n  b # c\nz: [\n").as_deref(), Some("a b"));
        assert_eq!(deployed("q: a\n\t#x\n  b\nz: [\n").as_deref(), Some("a"));
    }

    /// A plain scalar whose last byte is source byte 0 ends after it, at 1: the end is the last
    /// mapped byte plus one, which a `-` would underflow.
    #[test]
    fn a_plain_scalar_at_the_start_of_the_source_ends_after_its_last_byte() {
        let scalar = scalar_at("x\n", 0, 0).unwrap();
        assert_eq!(scalar.text(), "x");
        assert_eq!(scalar.end(), 1);
        let later = scalar_at("ab\n", 0, 0).unwrap();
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
