//! Format-preserving edits of a YAML object file.
//!
//! Each value an [`Op`] changes is replaced over the characters it occupies,
//! located through the node tree (never by line, never by re-serialising), so
//! comments, key order, quoting, indentation and line endings elsewhere stay
//! byte for byte. The result is read back and must equal the original
//! document with exactly the ops applied ([`Error::Changed`] otherwise), the
//! check [`crate::promotion`] makes of a status rewrite.
//!
//! A multi-line string is written as a literal block scalar (`|`, `|-`),
//! never as broken quoting; a text a block cannot hold (control characters,
//! trailing blank lines, a line of blanks) is written double-quoted, with
//! escapes. A value that is an anchor, an alias or tagged is not rewritten
//! ([`Error::Unsupported`]).

use opentide_core::node::{CharOffsets, scalar_end};
use opentide_schema::configuration::merge::to_json;
use opentide_schema::node::{self, Document};
use opentide_schema::tree::{Node, Value as Tree};

use crate::promotion;

/// One step of a path into a document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seg {
    /// A mapping's key.
    Key(String),
    /// A sequence's index.
    Index(usize),
}

impl Seg {
    /// A key.
    pub fn key(name: &str) -> Self {
        Self::Key(name.to_owned())
    }
}

/// The text of a path, `configurations.sentinel.query`, `items[1]`.
pub fn dotted(path: &[Seg]) -> String {
    let mut out = String::new();
    for seg in path {
        match seg {
            Seg::Key(name) => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name);
            }
            Seg::Index(index) => out.push_str(&format!("[{index}]")),
        }
    }
    out
}

/// What a value becomes.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// A string. Written in the style of the value it replaces (plain,
    /// single or double quoted, literal block); a text that style cannot
    /// hold is written as one that can.
    Text(String),
    /// A string written verbatim in the style of the value it replaces, plain
    /// where that was plain: for a date or a version the caller has checked
    /// (`2026-12-13`, `1.2.4`).
    Scalar(String),
    /// An integer, in the style of the value it replaces (quoted when that
    /// was).
    Int(i64),
    /// A sequence of integers, as the block or flow sequence it replaces.
    Ints(Vec<i64>),
}

/// An edit.
#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    /// Replace the value at `path`.
    Set {
        /// Where.
        path: Vec<Seg>,
        /// To what.
        value: Value,
    },
    /// Remove the mapping entry at `path` (its key and its value).
    Remove {
        /// Where.
        path: Vec<Seg>,
    },
}

impl Op {
    /// The path the op names.
    pub fn path(&self) -> &[Seg] {
        match self {
            Self::Set { path, .. } | Self::Remove { path } => path,
        }
    }
}

/// Why an edit was not made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The path names nothing in the file.
    NotFound(String),
    /// The value cannot be rewritten in place (an anchor, an alias, a tag,
    /// a value in a flow collection that a block cannot replace); says why.
    Unsupported(String),
    /// The file does not read as YAML.
    Unreadable(String),
    /// Two ops touch the same bytes.
    Overlap(String),
    /// Reading the result back found more changed than the ops name.
    Changed,
    /// The file mixes `\r\n` and `\n` line breaks, which an edit would unify.
    MixedLineEndings,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotFound(path) => write!(f, "{path} is not in the file"),
            Self::Unsupported(why) => f.write_str(why),
            Self::Unreadable(why) => write!(f, "the file does not read as YAML: {why}"),
            Self::Overlap(path) => write!(f, "two edits touch {path}"),
            Self::Changed => f.write_str("the edit would change more than the named values"),
            Self::MixedLineEndings => f.write_str("the file mixes \\r\\n and \\n line breaks"),
        }
    }
}

impl std::error::Error for Error {}

/// `text` from byte `from` to `to`; empty when either is not a char boundary
/// or out of range (an edit then fails its read-back).
fn part(text: &str, from: usize, to: usize) -> &str {
    text.get(from..to).unwrap_or_default()
}

/// `text` from byte `from` on.
fn after(text: &str, from: usize) -> &str {
    text.get(from..).unwrap_or_default()
}

/// `text` up to byte `to`.
fn before(text: &str, to: usize) -> &str {
    text.get(..to).unwrap_or_default()
}

/// A byte range replaced by a text.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Splice {
    start: usize,
    end: usize,
    text: String,
    path: String,
}

/// How a scalar is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Style {
    Plain,
    Single,
    Double,
    Block,
}

/// Applies `ops` to `source`.
///
/// # Errors
///
/// An [`Error`] naming why an op cannot be made, or that the result is not the
/// document the ops describe. Nothing is returned in part.
pub fn apply(source: &str, ops: &[Op]) -> Result<String, Error> {
    // Breaks are all `\r\n` or all `\n`: a lone `\n` beside a `\r\n`, or any
    // `\r` that is not part of one, is a mix an edit would unify.
    let stripped = source.replace("\r\n", "");
    if stripped.contains('\r') || (stripped.len() != source.len() && stripped.contains('\n')) {
        return Err(Error::MixedLineEndings);
    }
    let document = node::load(source).map_err(|error| Error::Unreadable(error.to_string()))?;
    let offsets = CharOffsets::new(source);
    let root = document
        .root_node()
        .ok_or_else(|| Error::NotFound(String::new()))?;
    let cx = Cx {
        source,
        offsets: &offsets,
    };
    let mut splices: Vec<Splice> = Vec::new();
    // The ops that change something: a block scalar the text holds as it is,
    // apart from its trailing line breaks, is left byte for byte (its `|`,
    // `|-` or `|+` included), not rewritten for a break that says nothing.
    let mut effective: Vec<&Op> = Vec::new();
    for op in ops {
        let path = dotted(op.path());
        let (key, node) = walk(root, op.path()).ok_or_else(|| Error::NotFound(path.clone()))?;
        if let Op::Set {
            value: Value::Text(text) | Value::Scalar(text),
            ..
        } = op
            && matches!(cx.style(node), Ok((Style::Block, _, _)))
            && to_json(node)
                .as_str()
                .is_some_and(|held| held.trim_end_matches('\n') == text.trim_end_matches('\n'))
        {
            continue;
        }
        effective.push(op);
        match op {
            Op::Set { value, .. } => cx.set(key, node, value, &path, &mut splices)?,
            Op::Remove { .. } => {
                let key = key
                    .ok_or_else(|| Error::Unsupported(format!("{path} is not a mapping entry")))?;
                splices.push(cx.remove(key, node, &path)?);
            }
        }
    }
    splices.sort_by_key(|splice| (splice.start, splice.end));
    for pair in splices.windows(2) {
        if pair[0].end > pair[1].start {
            return Err(Error::Overlap(pair[1].path.clone()));
        }
    }
    // A file with `\r\n` breaks gets them in what is inserted too.
    let crlf = source.contains("\r\n");
    let mut out = String::with_capacity(source.len());
    let mut at = 0;
    for splice in &splices {
        out.push_str(part(source, at, splice.start));
        if crlf {
            out.push_str(&splice.text.replace('\n', "\r\n"));
        } else {
            out.push_str(&splice.text);
        }
        at = splice.end;
    }
    out.push_str(after(source, at));
    verify(&document, &out, &effective)?;
    Ok(out)
}

/// The result must read back as the original with the ops applied.
fn verify(before: &Document, after: &str, ops: &[&Op]) -> Result<(), Error> {
    let loaded = node::load(after).map_err(|error| Error::Unreadable(error.to_string()))?;
    let mut expected = before.root_node().map_or(serde_json::Value::Null, to_json);
    for op in ops {
        match *op {
            Op::Set { path, value } => {
                let Some(slot) = json_at(&mut expected, path) else {
                    return Err(Error::Changed);
                };
                *slot = match value {
                    Value::Text(text) | Value::Scalar(text) => {
                        serde_json::Value::String(text.clone())
                    }
                    // An integer written into a quoted slot is still a string.
                    Value::Int(number) if slot.is_string() => {
                        serde_json::Value::String(number.to_string())
                    }
                    Value::Int(number) => serde_json::Value::from(*number),
                    Value::Ints(numbers) => serde_json::Value::Array(
                        numbers
                            .iter()
                            .map(|n| serde_json::Value::from(*n))
                            .collect(),
                    ),
                };
            }
            Op::Remove { path } => {
                let Some((Seg::Key(last), parent)) = path.split_last() else {
                    return Err(Error::Changed);
                };
                let Some(serde_json::Value::Object(map)) = json_at(&mut expected, parent) else {
                    return Err(Error::Changed);
                };
                if map.remove(last).is_none() {
                    return Err(Error::Changed);
                }
            }
        }
    }
    let actual = loaded.root_node().map_or(serde_json::Value::Null, to_json);
    if actual == expected {
        Ok(())
    } else {
        Err(Error::Changed)
    }
}

fn json_at<'a>(
    mut json: &'a mut serde_json::Value,
    path: &[Seg],
) -> Option<&'a mut serde_json::Value> {
    for seg in path {
        json = match seg {
            Seg::Key(name) => json.get_mut(name.as_str())?,
            Seg::Index(index) => json.get_mut(*index)?,
        };
    }
    Some(json)
}

/// The node at `path`, and the key node that names it when it is a mapping's
/// value.
fn walk<'d>(root: Node<'d>, path: &[Seg]) -> Option<(Option<Node<'d>>, Node<'d>)> {
    let mut at = (None, root);
    for seg in path {
        at = match seg {
            Seg::Key(name) => {
                let entry = at.1.entry(name)?;
                (Some(entry.key), entry.value)
            }
            Seg::Index(index) => (None, at.1.items()?.get(*index)?),
        };
    }
    Some(at)
}

struct Cx<'a> {
    source: &'a str,
    offsets: &'a CharOffsets,
}

impl Cx<'_> {
    fn start(&self, node: Node<'_>) -> usize {
        self.offsets.byte(node.start().index())
    }

    fn end(&self, node: Node<'_>) -> usize {
        self.offsets.byte(node.end().index())
    }

    /// Where line `at` is on starts.
    fn line_start(&self, at: usize) -> usize {
        before(self.source, at).rfind('\n').map_or(0, |i| i + 1)
    }

    /// Where the line `at` is on ends, before its break.
    fn line_end(&self, at: usize) -> usize {
        after(self.source, at)
            .find('\n')
            .map_or(self.source.len(), |i| at + i)
    }

    /// The columns (bytes) from the start of the line to `at`, when only
    /// blanks and sequence dashes come before it: a key that starts a line of
    /// a block mapping.
    fn block_column(&self, at: usize) -> Option<usize> {
        let before = part(self.source, self.line_start(at), at);
        before
            .chars()
            .all(|c| c == ' ' || c == '-')
            .then_some(before.len())
    }

    fn style(&self, node: Node<'_>) -> Result<(Style, usize, usize), Error> {
        let start = self.start(node);
        let end = self.end(node).max(start);
        let first = self.source.as_bytes().get(start).copied();
        if matches!(first, Some(b'!' | b'&' | b'*')) {
            return Err(Error::Unsupported(
                "the value is an anchor, an alias or tagged".to_owned(),
            ));
        }
        Ok(match first {
            Some(b'|' | b'>') => (Style::Block, start, end),
            Some(b'"') => (Style::Double, start, scalar_end(self.source, start, end)),
            Some(b'\'') => (Style::Single, start, scalar_end(self.source, start, end)),
            _ => (
                Style::Plain,
                start,
                start + part(self.source, start, end).trim_end().len(),
            ),
        })
    }

    fn set(
        &self,
        key: Option<Node<'_>>,
        node: Node<'_>,
        value: &Value,
        path: &str,
        out: &mut Vec<Splice>,
    ) -> Result<(), Error> {
        match (value, node.value()) {
            (Value::Ints(numbers), Tree::Seq(_)) => self.set_ints(node, numbers, path, out),
            (Value::Ints(_), _) => Err(Error::Unsupported(format!("{path} is not a sequence"))),
            (_, Tree::Seq(_) | Tree::Map(_)) => {
                Err(Error::Unsupported(format!("{path} is not a scalar")))
            }
            (value, _) => {
                let (style, start, end) = self.style(node)?;
                let splice = if style == Style::Block {
                    self.set_block(key, start, value, path)?
                } else {
                    self.set_inline(key, style, (start, end), value, path)?
                };
                out.push(splice);
                Ok(())
            }
        }
    }

    /// A scalar written on its key's line, replaced by `value`.
    fn set_inline(
        &self,
        key: Option<Node<'_>>,
        style: Style,
        (start, end): (usize, usize),
        value: &Value,
        path: &str,
    ) -> Result<Splice, Error> {
        let text = match value {
            Value::Int(number) => {
                let digits = number.to_string();
                match style {
                    Style::Single => format!("'{digits}'"),
                    Style::Double => format!("\"{digits}\""),
                    _ => digits,
                }
            }
            Value::Scalar(text) => match style {
                Style::Single => single_quoted(text).unwrap_or_else(|| node::double_quoted(text)),
                Style::Double => node::double_quoted(text),
                _ => text.clone(),
            },
            Value::Text(text) => {
                // A multi-line text is a block scalar where one can sit: on a
                // block mapping's key, with nothing after the scalar on its
                // line.
                let alone = part(self.source, end, self.line_end(end)).trim().is_empty();
                let column = key.and_then(|key| self.block_column(self.start(key)));
                match (text.contains('\n'), column) {
                    (true, Some(column)) if alone => {
                        let indent = column + 2;
                        render_block(text, "|", 2, indent, "", None)
                            .unwrap_or_else(|| node::double_quoted(text))
                    }
                    _ => inline_text(text, style),
                }
            }
            Value::Ints(_) => return Err(Error::Unsupported(format!("{path} is not a sequence"))),
        };
        Ok(Splice {
            start,
            end,
            text,
            path: path.to_owned(),
        })
    }

    /// A block scalar replaced by `value`: the header's trailing comment is
    /// kept, and the lines after it are replaced by the new text. The region
    /// ends before the last content line's break, so what follows (blank
    /// lines, the next key) is not touched.
    fn set_block(
        &self,
        key: Option<Node<'_>>,
        start: usize,
        value: &Value,
        path: &str,
    ) -> Result<Splice, Error> {
        let (Value::Text(text) | Value::Scalar(text)) = value else {
            return Err(Error::Unsupported(format!(
                "{path} is a block scalar, not a number"
            )));
        };
        let parent = key
            .and_then(|key| self.block_column(self.start(key)))
            .ok_or_else(|| {
                Error::Unsupported(format!("{path} is a block scalar outside a block mapping"))
            })?;
        let header_end = self.line_end(start);
        let header = part(self.source, start, header_end).trim_end_matches('\r');
        let token = header.find(char::is_whitespace).unwrap_or(header.len());
        let rest = after(header, token);
        // An explicit indentation indicator (`|2`) puts the content `N` columns
        // in from the key.
        let explicit = before(header, token)
            .chars()
            .find_map(|c| c.to_digit(10))
            .and_then(|digits| usize::try_from(digits).ok())
            .map(|digits| parent + digits);
        let (content_end, content_indent) = self.content(header_end, parent, explicit);
        let indent = explicit.or(content_indent).unwrap_or(parent + 2);
        let marker = if header.starts_with('>') && !text.contains('\n') && !text.starts_with(' ') {
            ">"
        } else {
            "|"
        };
        // A `|+` block stays `|+` when the text ends with exactly the breaks
        // it would read back with: its last line's and the blank lines that
        // follow it, which belong to its value. Anything else is said by the
        // text's own end (`|` or `|-`): the read-back is exact.
        let breaks = text.len() - text.trim_end_matches('\n').len();
        let keep = Chomp::of(before(header, token)) == Chomp::Keep
            && breaks == 1 + self.blank_lines_after(content_end);
        let kept_text;
        let (text, kept) = if keep {
            kept_text = format!("{}\n", text.trim_end_matches('\n'));
            (kept_text.as_str(), Some(Chomp::Keep))
        } else {
            (text.as_str(), None)
        };
        let body = match render_block(text, marker, indent - parent, indent, rest, kept) {
            Some(block) => block,
            // A block cannot hold the text: the value is quoted on the key's
            // line, and the comment stays after it.
            None => format!("{}{rest}", node::double_quoted(text)),
        };
        Ok(Splice {
            start,
            end: content_end,
            text: body,
            path: path.to_owned(),
        })
    }

    /// How many blank lines follow the line that ends at `end` (before its
    /// break), up to the next line with text or the end of the file.
    fn blank_lines_after(&self, end: usize) -> usize {
        let len = self.source.len();
        let mut count = 0;
        let mut cursor = end;
        while cursor < len {
            let line_start = cursor + 1;
            if line_start >= len {
                break;
            }
            let line_end = self.line_end(line_start);
            if !part(self.source, line_start, line_end).trim().is_empty() || line_end >= len {
                break;
            }
            count += 1;
            cursor = line_end;
        }
        count
    }

    /// The end (before its break) of the last non-blank line after
    /// `header_end` indented deeper than `parent`, and the indent of the
    /// first; `header_end` and `None` when there is none.
    fn content(
        &self,
        header_end: usize,
        parent: usize,
        explicit: Option<usize>,
    ) -> (usize, Option<usize>) {
        let len = self.source.len();
        let mut end = header_end;
        let mut indent = None;
        let mut cursor = header_end;
        while cursor < len {
            let line_start = cursor + 1;
            let line_end = self.line_end(line_start);
            let line = part(self.source, line_start, line_end);
            cursor = line_end;
            if line.trim().is_empty() {
                continue;
            }
            let deep = line.len() - line.trim_start_matches(' ').len();
            // Once the first content line sets the indent, a line indented less
            // than it (a comment, say) is not the block's.
            // An explicit indicator fixes the indent; else it is the first
            // line's.
            let floor = explicit.or(indent);
            if deep <= parent || floor.is_some_and(|floor| deep < floor) {
                break;
            }
            indent.get_or_insert(deep);
            // Before the line's `\r`, when its break is `\r\n`.
            end = if line.ends_with('\r') {
                line_end - 1
            } else {
                line_end
            };
        }
        (end, indent)
    }

    /// A sequence of integers replaced by `numbers`.
    fn set_ints(
        &self,
        node: Node<'_>,
        numbers: &[i64],
        path: &str,
        out: &mut Vec<Splice>,
    ) -> Result<(), Error> {
        let start = self.start(node);
        let end = self.end(node).max(start);
        let Tree::Seq(items) = node.value() else {
            return Err(Error::Unsupported(format!("{path} is not a sequence")));
        };
        if self.source.as_bytes().get(start) == Some(&b'[') {
            let close = part(self.source, start, end)
                .rfind(']')
                .map_or(end, |at| start + at + 1);
            if part(self.source, start, close).contains('#') {
                return Err(Error::Unsupported(format!(
                    "{path} is a flow sequence with a comment inside, which a rewrite would lose"
                )));
            }
            let list: Vec<String> = numbers.iter().map(i64::to_string).collect();
            out.push(Splice {
                start,
                end: close,
                text: format!("[{}]", list.join(", ")),
                path: path.to_owned(),
            });
            return Ok(());
        }
        let held: Vec<Option<i64>> = items
            .iter()
            .map(|item| match item.value() {
                Tree::Int(number) => Some(number),
                _ => None,
            })
            .collect();
        if held.iter().any(Option::is_none) {
            return Err(Error::Unsupported(format!(
                "{path} holds a value that is not an integer"
            )));
        }
        // The last item's line: where it starts, where its text ends (before
        // a `\r`), and whether it is kept.
        let mut last: Option<(usize, usize, bool)> = None;
        let mut indent = 0;
        let mut seen: Vec<i64> = Vec::new();
        for (item, number) in items.iter().zip(held.iter().flatten()) {
            let item_start = self.start(item);
            let line_start = self.line_start(item_start);
            let line_end = self.line_end(item_start);
            let content_end = if part(self.source, line_start, line_end).ends_with('\r') {
                line_end - 1
            } else {
                line_end
            };
            indent = item_start - line_start;
            // The dash sits before the value on the item's line.
            let dash = part(self.source, line_start, item_start).trim() == "-";
            if !dash {
                return Err(Error::Unsupported(format!(
                    "{path} is not written as a block sequence"
                )));
            }
            let kept = numbers.contains(number) && !seen.contains(number);
            if kept {
                seen.push(*number);
            } else {
                // The item's line goes, with its comment.
                let to = (line_end + 1).min(self.source.len());
                out.push(Splice {
                    start: line_start,
                    end: to,
                    text: String::new(),
                    path: path.to_owned(),
                });
            }
            last = Some((line_start, content_end, kept));
        }
        let added: Vec<&i64> = numbers.iter().filter(|n| !seen.contains(n)).collect();
        if let (false, Some((line_start, content_end, kept))) = (added.is_empty(), last) {
            let lines: Vec<String> = added
                .iter()
                .map(|number| format!("{}- {number}", " ".repeat(indent.saturating_sub(2))))
                .collect();
            // After the last kept line; or, when that line goes, in its place.
            let (at, text) = if kept {
                (content_end, format!("\n{}", lines.join("\n")))
            } else {
                (line_start, format!("{}\n", lines.join("\n")))
            };
            out.push(Splice {
                start: at,
                end: at,
                text,
                path: path.to_owned(),
            });
        }
        Ok(())
    }

    /// The whole entry of `key`: its line to the last line of its value.
    fn remove(&self, key: Node<'_>, value: Node<'_>, path: &str) -> Result<Splice, Error> {
        let key_start = self.start(key);
        let line = self.line_start(key_start);
        let column = self
            .block_column(key_start)
            .filter(|_| !part(self.source, line, key_start).contains('-'))
            .ok_or_else(|| {
                Error::Unsupported(format!(
                    "{path} is in a flow mapping, a sequence item or shares its line"
                ))
            })?;
        let len = self.source.len();
        let mut last = self.line_end(key_start);
        let mut cursor = last;
        while cursor < len {
            let line_start = cursor + 1;
            if line_start >= len {
                break;
            }
            let line_end = self.line_end(line_start);
            let text = part(self.source, line_start, line_end);
            cursor = line_end;
            if text.trim().is_empty() {
                continue;
            }
            let deep = text.len() - text.trim_start_matches(' ').len();
            // A block sequence may sit at its key's indent.
            let dash = deep == column
                && text.trim_start().starts_with("- ")
                && matches!(value.value(), Tree::Seq(_));
            if deep <= column && !dash {
                break;
            }
            last = line_end;
        }
        let end = if last < len { last + 1 } else { last };
        Ok(Splice {
            start: line,
            end,
            text: String::new(),
            path: path.to_owned(),
        })
    }
}

/// `text` as a single-line scalar in `style`.
fn inline_text(text: &str, style: Style) -> String {
    // A character a YAML reader takes for a line break or drops cannot sit
    // in a plain or single-quoted scalar.
    if text.chars().any(is_break_like) && style != Style::Double {
        return node::double_quoted(text);
    }
    match style {
        Style::Single => single_quoted(text).unwrap_or_else(|| node::double_quoted(text)),
        Style::Double => node::double_quoted(text),
        Style::Plain | Style::Block => {
            promotion::replacement(text).unwrap_or_else(|_| node::double_quoted(text))
        }
    }
}

/// A character a YAML reader reads as a line break (NEL, line and paragraph
/// separators) or drops (a byte order mark).
fn is_break_like(c: char) -> bool {
    matches!(c, '\u{85}' | '\u{2028}' | '\u{2029}' | '\u{feff}')
}

/// `'text'`, for a text with no line break or control character.
fn single_quoted(text: &str) -> Option<String> {
    if text.chars().any(|c| c.is_control() || is_break_like(c)) || text.is_empty() {
        return None;
    }
    Some(format!("'{}'", text.replace('\'', "''")))
}

/// The chomping indicator of a block scalar's header: what the end of its
/// last line holds (`|-` strips every break, `|` keeps one, `|+` keeps all).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Chomp {
    /// `-`.
    Strip,
    /// No indicator.
    Clip,
    /// `+`.
    Keep,
}

impl Chomp {
    /// The indicator a block scalar's header token (`|`, `>-`, `|2+`) carries.
    fn of(token: &str) -> Self {
        if token.contains('-') {
            Self::Strip
        } else if token.contains('+') {
            Self::Keep
        } else {
            Self::Clip
        }
    }
}

/// `text` as a block scalar: the header (`|` or `>`, an indentation
/// indicator of `indicator` when the first line starts with a blank, a chomping
/// indicator, then `rest`, the header's trailing comment) and its lines, each
/// indented by `indent`; no break after the last line. `None` when a block
/// cannot hold the text: a control character, a line of blanks only, more than
/// one break at the end, an empty text, or a character a YAML parser reads as a
/// break (NEL, line and paragraph separators) or drops (a BOM).
fn render_block(
    text: &str,
    marker: &str,
    indicator: usize,
    indent: usize,
    rest: &str,
    kept: Option<Chomp>,
) -> Option<String> {
    if text.is_empty() {
        return None;
    }
    let forbidden = |c: char| {
        (c.is_control() && c != '\n' && c != '\t')
            || matches!(c, '\u{85}' | '\u{2028}' | '\u{2029}' | '\u{feff}')
    };
    if text.chars().any(forbidden) {
        return None;
    }
    let body = text.strip_suffix('\n').unwrap_or(text);
    let ends_with_break = body.len() != text.len();
    if ends_with_break && (body.is_empty() || body.ends_with('\n')) {
        return None;
    }
    // The text says how it ends: a break clips (`|`), none strips (`|-`), and
    // a block the source kept (`|+`) stays kept while the text still ends
    // with a break. The read-back is exact, so no indicator the text cannot
    // be read back through is kept.
    let chomp = match (kept, ends_with_break) {
        (Some(Chomp::Keep), true) => "+",
        (_, true) => "",
        (_, false) => "-",
    };
    if body
        .split('\n')
        .any(|line| !line.is_empty() && line.trim().is_empty())
    {
        return None;
    }
    if marker == ">" && (body.contains('\n') || body.starts_with([' ', '\t'])) {
        return None;
    }
    let mut out = String::from(marker);
    // The parser takes the indent from the first line that is not empty.
    let first = body.split('\n').find(|line| !line.is_empty());
    if first.is_some_and(|line| line.starts_with([' ', '\t'])) {
        out.push_str(&indicator.to_string());
    }
    out.push_str(chomp);
    out.push_str(rest);
    for line in body.split('\n') {
        out.push('\n');
        if !line.is_empty() {
            out.push_str(&" ".repeat(indent));
            out.push_str(line);
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(path: &str) -> Vec<Seg> {
        path.split('.').map(Seg::key).collect()
    }

    fn set(path: &str, value: Value) -> Op {
        Op::Set {
            path: key(path),
            value,
        }
    }

    fn text(path: &str, text: &str) -> Op {
        set(path, Value::Text(text.to_owned()))
    }

    fn edit(source: &str, ops: &[Op]) -> String {
        apply(source, ops).unwrap()
    }

    #[test]
    fn a_plain_value_is_replaced_and_its_comment_stays() {
        let before = "# top\na:\n  q: old # keep\n  r: 1\n";
        let after = "# top\na:\n  q: new value # keep\n  r: 1\n";
        assert_eq!(edit(before, &[text("a.q", "new value")]), after);
    }

    #[test]
    fn a_quoted_value_keeps_its_quotes() {
        let before = "a:\n  q: 'x'  # c\n  r: \"y\"  # d\n";
        let after = "a:\n  q: 'it''s'  # c\n  r: \"a\\\"b\"  # d\n";
        assert_eq!(
            edit(before, &[text("a.q", "it's"), text("a.r", "a\"b")]),
            after
        );
    }

    #[test]
    fn a_plain_value_that_yaml_would_read_as_another_type_is_quoted() {
        let before = "a:\n  q: x\n  r: x\n  s: x\n";
        let after = "a:\n  q: \"yes\"\n  r: \"a: b\"\n  s: \"12\"\n";
        assert_eq!(
            edit(
                before,
                &[text("a.q", "yes"), text("a.r", "a: b"), text("a.s", "12")]
            ),
            after
        );
    }

    #[test]
    fn a_multi_line_text_becomes_a_literal_block() {
        let before = "a:\n  q: old\n  r: 1\n";
        let after = "a:\n  q: |\n    one\n    two\n  r: 1\n";
        assert_eq!(edit(before, &[text("a.q", "one\ntwo\n")]), after);
        // No final break: strip.
        let after = "a:\n  q: |-\n    one\n    two\n  r: 1\n";
        assert_eq!(edit(before, &[text("a.q", "one\ntwo")]), after);
    }

    #[test]
    fn a_block_scalar_is_replaced_over_its_own_lines() {
        let before = "a:\n  q: |\n    one\n    two\n\n  # c\n  r: 'x'\n";
        let after = "a:\n  q: |\n    x\n    y\n    z\n\n  # c\n  r: 'x'\n";
        assert_eq!(edit(before, &[text("a.q", "x\ny\nz\n")]), after);
    }

    #[test]
    fn a_block_scalar_keeps_its_indentation_and_header_comment() {
        let before = "a:\n  q: |- # note\n      deep\n      deeper\n  r: 1\n";
        let after = "a:\n  q: |- # note\n      one\n      two\n  r: 1\n";
        assert_eq!(edit(before, &[text("a.q", "one\ntwo")]), after);
    }

    #[test]
    fn a_block_scalar_at_the_end_of_a_file_is_replaced() {
        let before = "q: |\n  one\n";
        assert_eq!(edit(before, &[text("q", "two\n")]), "q: |\n  two\n");
        let before = "q: |\n  one";
        assert_eq!(
            edit(before, &[text("q", "two\nthree")]),
            "q: |-\n  two\n  three"
        );
    }

    #[test]
    fn a_text_a_block_cannot_hold_is_written_double_quoted() {
        let before = "a:\n  q: |\n    one\n  r: 1\n";
        for held in ["a\u{7}b\nc", "x\n\n", "one\n   \ntwo", "a\u{2028}b\nc"] {
            let after = edit(before, &[text("a.q", held)]);
            let reloaded = node::load(&after).unwrap();
            let value = reloaded
                .root_node()
                .unwrap()
                .get("a")
                .unwrap()
                .get("q")
                .unwrap();
            assert_eq!(value.as_str(), Some(held));
            assert!(after.ends_with("\n  r: 1\n"), "{after:?}");
        }
    }

    #[test]
    fn a_first_line_that_starts_with_a_blank_gets_an_indentation_indicator() {
        let before = "a:\n  q: old\n";
        let after = edit(before, &[text("a.q", "  two\nthree\n")]);
        assert_eq!(after, "a:\n  q: |2\n      two\n    three\n");
        let value = node::load(&after).unwrap();
        assert_eq!(
            value
                .root_node()
                .unwrap()
                .get("a")
                .unwrap()
                .get("q")
                .unwrap()
                .as_str(),
            Some("  two\nthree\n")
        );
    }

    #[test]
    fn a_multi_line_text_beside_a_comment_is_quoted_not_blocked() {
        let before = "a:\n  q: old # why\n";
        let after = edit(before, &[text("a.q", "one\ntwo")]);
        assert_eq!(after, "a:\n  q: \"one\\ntwo\" # why\n");
    }

    #[test]
    fn crlf_files_stay_crlf() {
        let before = "a:\r\n  q: |\r\n    one\r\n    two\r\n  r: 1\r\n";
        let after = "a:\r\n  q: |\r\n    x\r\n    y\r\n    z\r\n  r: 1\r\n";
        assert_eq!(edit(before, &[text("a.q", "x\ny\nz\n")]), after);
        let before = "a:\r\n  q: old\r\n  r: 1\r\n";
        assert_eq!(
            edit(before, &[text("a.q", "x\ny\n")]),
            "a:\r\n  q: |\r\n    x\r\n    y\r\n  r: 1\r\n"
        );
    }

    #[test]
    fn a_date_and_a_version_keep_their_style() {
        let before = "metadata:\n  version: 1\n  modified: \"2026-01-02\"\n  created: 2026-01-01\n";
        let after = "metadata:\n  version: 2\n  modified: \"2026-12-13\"\n  created: 2026-01-01\n";
        assert_eq!(
            edit(
                before,
                &[
                    set("metadata.version", Value::Int(2)),
                    set("metadata.modified", Value::Scalar("2026-12-13".into()))
                ]
            ),
            after
        );
        let before = "metadata:\n  modified: 2026-01-02\n  version: '1.2.3'\n";
        let after = "metadata:\n  modified: 2026-12-13\n  version: '1.2.4'\n";
        assert_eq!(
            edit(
                before,
                &[
                    set("metadata.modified", Value::Scalar("2026-12-13".into())),
                    set("metadata.version", Value::Scalar("1.2.4".into()))
                ]
            ),
            after
        );
    }

    #[test]
    fn an_integer_in_a_quoted_slot_stays_quoted() {
        let before = "v: \"3\"\n";
        assert_eq!(edit(before, &[set("v", Value::Int(4))]), "v: \"4\"\n");
        let before = "v: '3'\n";
        assert_eq!(edit(before, &[set("v", Value::Int(42))]), "v: '42'\n");
        let before = "v: 3\n";
        assert_eq!(edit(before, &[set("v", Value::Int(42))]), "v: 42\n");
    }

    #[test]
    fn a_literal_block_is_indented_two_columns_in_from_its_key() {
        // At the top (column 0), and four columns in: not twice the column.
        assert_eq!(
            edit("q: old\nr: 1\n", &[text("q", "one\ntwo\n")]),
            "q: |\n  one\n  two\nr: 1\n"
        );
        let before = "a:\n  b:\n    q: old\n    r: 1\n";
        assert_eq!(
            edit(before, &[text("a.b.q", "one\ntwo\n")]),
            "a:\n  b:\n    q: |\n      one\n      two\n    r: 1\n"
        );
    }

    #[test]
    fn a_flow_list_of_integers_is_replaced() {
        let before = "b:\n  policies: [101, 102]  # opentide\n  next: 1\n";
        let after = "b:\n  policies: [102, 7]  # opentide\n  next: 1\n";
        assert_eq!(
            edit(before, &[set("b.policies", Value::Ints(vec![102, 7]))]),
            after
        );
    }

    #[test]
    fn a_block_list_of_integers_keeps_the_items_that_stay() {
        let before = "b:\n  policies:\n    - 101 # one\n    - 102\n    - 103 # three\n  next: 1\n";
        let after = "b:\n  policies:\n    - 101 # one\n    - 103 # three\n    - 9\n  next: 1\n";
        assert_eq!(
            edit(before, &[set("b.policies", Value::Ints(vec![101, 103, 9]))]),
            after
        );
    }

    #[test]
    fn a_block_entry_is_removed_with_its_lines_and_no_others() {
        let before = "c:\n  a:\n    x: 1\n    # inside\n    y: 2\n\n  b:\n    z: 3\n  d: 4\ne: 5\n";
        let after = "c:\n\n  b:\n    z: 3\n  d: 4\ne: 5\n";
        let removed = edit(before, &[Op::Remove { path: key("c.a") }]);
        assert_eq!(removed, after);
        let last = edit(before, &[Op::Remove { path: key("c.d") }]);
        assert_eq!(
            last,
            "c:\n  a:\n    x: 1\n    # inside\n    y: 2\n\n  b:\n    z: 3\ne: 5\n"
        );
    }

    #[test]
    fn a_removed_entry_at_the_end_of_a_file_takes_its_last_line() {
        let before = "c:\n  a: 1\n  b:\n    z: 3";
        assert_eq!(
            edit(before, &[Op::Remove { path: key("c.b") }]),
            "c:\n  a: 1\n"
        );
    }

    #[test]
    fn a_sequence_at_its_key_s_indent_goes_with_the_key() {
        let before = "c:\n  a:\n  - 1\n  - 2\n  b: 3\n";
        assert_eq!(
            edit(before, &[Op::Remove { path: key("c.a") }]),
            "c:\n  b: 3\n"
        );
    }

    #[test]
    fn what_is_not_rewritable_is_refused() {
        let anchored = "a:\n  q: &x old\n  r: *x\n";
        assert!(matches!(
            apply(anchored, &[text("a.r", "n")]),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(
            apply(anchored, &[text("a.q", "n")]),
            Err(Error::Unsupported(_))
        ));
        let flow = "a: {q: x, r: y}\n";
        assert!(matches!(
            apply(flow, &[Op::Remove { path: key("a.q") }]),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(
            apply("a: 1\n", &[text("b", "x")]),
            Err(Error::NotFound(_))
        ));
        assert!(matches!(
            apply("a: [1]\n", &[text("a", "x")]),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(apply("a: : :\n", &[]), Err(Error::Unreadable(_))));
        assert!(matches!(
            apply("a: 1\n", &[text("a", "x"), text("a", "y")]),
            Err(Error::Overlap(_))
        ));
    }

    #[test]
    fn everything_outside_the_edited_values_is_byte_for_byte() {
        let before = "\
# header
name:    Spaced   # c
metadata:
    version:   7
    modified:  \"2026-01-02\"   # when
    tags: [a,   b]
description: >-
    folded text
    here
configurations:
    sentinel:
        query: 'old'     # q
        alert:
            severity:  Low
    other: {k: v}
";
        let after = before
            .replace("'old'     # q", "'new'     # q")
            .replace("severity:  Low", "severity:  High");
        let got = edit(
            before,
            &[
                text("configurations.sentinel.query", "new"),
                text("configurations.sentinel.alert.severity", "High"),
            ],
        );
        assert_eq!(got, after);
    }

    #[test]
    fn no_ops_leave_the_text_as_it_is() {
        let before = "a:  1 # x\n\n\nb: [1,2]\n";
        assert_eq!(edit(before, &[]), before);
    }

    #[test]
    fn a_sequence_item_is_replaced_by_its_index() {
        let before = "list:\n  - a # first\n  - 'b'\n";
        let ops = [
            Op::Set {
                path: vec![Seg::key("list"), Seg::Index(1)],
                value: Value::Text("c d".into()),
            },
            Op::Set {
                path: vec![Seg::key("list"), Seg::Index(0)],
                value: Value::Text("z".into()),
            },
        ];
        assert_eq!(edit(before, &ops), "list:\n  - z # first\n  - 'c d'\n");
    }

    #[test]
    fn a_path_is_written_with_dots_and_indexes() {
        assert_eq!(
            dotted(&[Seg::key("a"), Seg::Index(2), Seg::key("b")]),
            "a[2].b"
        );
        assert_eq!(dotted(&[Seg::Index(0)]), "[0]");
        assert_eq!(dotted(&[]), "");
        assert_eq!(dotted(&[Seg::key("a"), Seg::key("b")]), "a.b");
    }

    #[test]
    fn each_error_says_what_it_is() {
        assert_eq!(
            Error::NotFound("a.b".into()).to_string(),
            "a.b is not in the file"
        );
        assert_eq!(Error::Unsupported("why".into()).to_string(), "why");
        assert!(
            Error::Unreadable("x".into())
                .to_string()
                .contains("does not read as YAML")
        );
        assert_eq!(Error::Overlap("a".into()).to_string(), "two edits touch a");
        assert!(
            Error::Changed
                .to_string()
                .contains("more than the named values")
        );
    }

    #[test]
    fn a_number_cannot_replace_a_block_and_a_list_only_a_list() {
        let block = "q: |\n  one\n";
        assert!(matches!(
            apply(block, &[set("q", Value::Int(1))]),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(
            apply("q: 1\n", &[set("q", Value::Ints(vec![1]))]),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(
            apply("q: [a, b]\n", &[set("q", Value::Ints(vec![1]))]),
            Ok(text) if text == "q: [1]\n"
        ));
        assert!(matches!(
            apply("q:\n  - a\n", &[set("q", Value::Ints(vec![1]))]),
            Err(Error::Unsupported(_))
        ));
        // A sequence item cannot be removed as an entry.
        assert!(matches!(
            apply(
                "q:\n  - a\n",
                &[Op::Remove {
                    path: vec![Seg::key("q"), Seg::Index(0)]
                }]
            ),
            Err(Error::Unsupported(_))
        ));
        // An entry that starts a sequence item is not split.
        assert!(matches!(
            apply(
                "- k: 1\n  j: 2\n",
                &[Op::Remove {
                    path: vec![Seg::Index(0), Seg::key("k")]
                }]
            ),
            Err(Error::Unsupported(_))
        ));
    }

    #[test]
    fn a_scalar_in_a_block_slot_is_written_as_a_block() {
        let before = "a:\n  q: |\n    one\n  r: 1\n";
        let after = "a:\n  q: |-\n    new\n  r: 1\n";
        assert_eq!(
            edit(before, &[set("a.q", Value::Scalar("new".into()))]),
            after
        );
    }

    #[test]
    fn a_folded_block_stays_folded_for_a_single_line_and_becomes_literal_otherwise() {
        let before = "a:\n  q: >-\n    fold\n    here\n  r: 1\n";
        assert_eq!(
            edit(before, &[text("a.q", "one line")]),
            "a:\n  q: >-\n    one line\n  r: 1\n"
        );
        assert_eq!(
            edit(before, &[text("a.q", "two\nlines")]),
            "a:\n  q: |-\n    two\n    lines\n  r: 1\n"
        );
        assert_eq!(
            edit(before, &[text("a.q", " lead")]),
            "a:\n  q: |1-\n     lead\n  r: 1\n".replace("|1-", "|2-")
        );
    }

    /// A block scalar the text holds as it is, apart from its trailing line
    /// breaks, is left byte for byte, whatever its indicator: no `|` becomes
    /// `|-` for a break that says nothing, and no comment, blank line or key
    /// around it moves.
    #[test]
    fn a_block_scalar_the_text_holds_as_it_is_stays_byte_for_byte() {
        // (header, the lines under it, what it reads as)
        for (header, lines, held) in [
            ("|", "    one\n    two\n", "one\ntwo\n"),
            ("|-", "    one\n    two\n", "one\ntwo"),
            ("|+", "    one\n    two\n\n", "one\ntwo\n\n"),
            (">", "    one\n", "one\n"),
            (">-", "    one\n", "one"),
            (">+", "    one\n\n", "one\n\n"),
            ("|2", "    one\n    two\n", "one\ntwo\n"),
        ] {
            let source = format!("a:\n  q: {header} # note\n{lines}  r: 1\n# tail\n");
            let bare = held.trim_end_matches('\n');
            for new in [held.to_owned(), bare.to_owned(), format!("{bare}\n")] {
                assert_eq!(
                    edit(&source, &[text("a.q", &new)]),
                    source,
                    "{header} held as {held:?}, written {new:?}"
                );
            }
        }
    }

    /// A value that does change takes the end its text says: a text that
    /// ends with a break is clipped (`|`), one that does not is stripped
    /// (`|-`): the read-back is exact. A `|+` block stays `|+` when the text
    /// ends with the breaks it reads back with (its last line's and the blank
    /// lines after it).
    #[test]
    fn a_changed_block_scalar_keeps_its_indicator_where_the_read_back_is_exact() {
        let keep = "a:\n  q: |+\n    one\n\n  r: 1\n";
        assert_eq!(
            edit(keep, &[text("a.q", "new\nlines\n\n")]),
            "a:\n  q: |+\n    new\n    lines\n\n  r: 1\n"
        );
        // One break less than the blank line asks for: clipped.
        assert_eq!(
            edit(keep, &[text("a.q", "new\n")]),
            "a:\n  q: |\n    new\n\n  r: 1\n"
        );
        let keep_last = "a:\n  q: |+\n    one\n";
        assert_eq!(
            edit(keep_last, &[text("a.q", "new\n")]),
            "a:\n  q: |+\n    new\n"
        );
        let clip = "a:\n  q: |\n    one\n  r: 1\n";
        assert_eq!(
            edit(clip, &[text("a.q", "new\n")]),
            "a:\n  q: |\n    new\n  r: 1\n"
        );
        assert_eq!(
            edit(clip, &[text("a.q", "new")]),
            "a:\n  q: |-\n    new\n  r: 1\n"
        );
        let strip = "a:\n  q: |-\n    one\n  r: 1\n";
        assert_eq!(
            edit(strip, &[text("a.q", "new")]),
            "a:\n  q: |-\n    new\n  r: 1\n"
        );
        assert_eq!(
            edit(strip, &[text("a.q", "new\n")]),
            "a:\n  q: |\n    new\n  r: 1\n"
        );
    }

    #[test]
    fn an_empty_text_is_written_quoted() {
        assert_eq!(edit("q: x\n", &[text("q", "")]), "q: \"\"\n");
        assert_eq!(edit("q: |\n  x\n", &[text("q", "")]), "q: \"\"\n");
        assert_eq!(edit("q: 'x'\n", &[text("q", "")]), "q: \"\"\n");
    }

    #[test]
    fn a_wrapped_plain_scalar_is_replaced_whole() {
        let before = "q: one\n  two\n  three\nr: 1\n";
        assert_eq!(edit(before, &[text("q", "x")]), "q: x\nr: 1\n");
    }

    #[test]
    fn a_block_keeps_a_tab_and_its_blank_lines_inside() {
        let before = "a:\n  q: |\n    x\n\n    y\n  r: 1\n";
        assert_eq!(
            edit(before, &[text("a.q", "p\n\nq\tr\n")]),
            "a:\n  q: |\n    p\n\n    q\tr\n  r: 1\n"
        );
    }

    #[test]
    fn a_block_is_bounded_by_the_next_key_at_a_lesser_or_equal_indent() {
        let before = "a:\n  q: |\n    one\n  r: |\n    two\ns: 1\n";
        assert_eq!(
            edit(before, &[text("a.q", "1\n"), text("a.r", "2\n")]),
            "a:\n  q: |\n    1\n  r: |\n    2\ns: 1\n"
        );
        // A top-level block scalar.
        let before = "q: |\n  one\nr: 2\n";
        assert_eq!(edit(before, &[text("q", "x\n")]), "q: |\n  x\nr: 2\n");
    }

    #[test]
    fn crlf_removal_and_block_edits_keep_every_break() {
        let before = "c:\r\n  a:\r\n    x: 1\r\n  b: 2\r\n";
        assert_eq!(
            edit(before, &[Op::Remove { path: key("c.a") }]),
            "c:\r\n  b: 2\r\n"
        );
        let before = "a:\r\n  q: |\r\n    one\r\n";
        assert_eq!(
            edit(before, &[text("a.q", "t")]),
            "a:\r\n  q: |-\r\n    t\r\n"
        );
    }

    #[test]
    fn an_edit_that_would_not_read_back_is_refused() {
        // The tool never produces one; the read-back is the net under it.
        let document = node::load("a: 1\n").unwrap();
        assert_eq!(verify(&document, "a: 2\n", &[]), Err(Error::Changed));
        assert_eq!(verify(&document, "a: 1\n", &[]), Ok(()));
        assert!(matches!(
            verify(&document, "a: : :\n", &[]),
            Err(Error::Unreadable(_))
        ));
        let wrong = [set("zzz", Value::Text("x".into()))];
        assert_eq!(
            verify(&document, "a: 1\n", &wrong.iter().collect::<Vec<_>>()),
            Err(Error::Changed)
        );
        let wrong = [Op::Remove { path: vec![] }];
        assert_eq!(
            verify(&document, "a: 1\n", &wrong.iter().collect::<Vec<_>>()),
            Err(Error::Changed)
        );
    }

    #[test]
    fn single_quotes_hold_what_they_can() {
        assert_eq!(single_quoted("it's"), Some("'it''s'".to_owned()));
        assert_eq!(single_quoted(""), None);
        assert_eq!(single_quoted("a\tb"), None);
        assert_eq!(single_quoted("a\nb"), None);
        assert_eq!(single_quoted("x"), Some("'x'".to_owned()));
    }

    #[test]
    fn a_block_header_follows_the_text() {
        assert_eq!(
            render_block("a\nb\n", "|", 2, 4, "", None),
            Some("|\n    a\n    b".to_owned())
        );
        assert_eq!(
            render_block("a", "|", 2, 4, " # c", None),
            Some("|- # c\n    a".to_owned())
        );
        assert_eq!(
            render_block("\ta", "|", 2, 4, "", None),
            Some("|2-\n    \ta".to_owned())
        );
        assert_eq!(render_block("a\nb", ">", 2, 4, "", None), None);
        assert_eq!(render_block(" a", ">", 2, 4, "", None), None);
        assert_eq!(render_block("\n", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\n\n", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\r\nb", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\n \nb", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\u{feff}", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\u{85}", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\u{2029}", "|", 2, 4, "", None), None);
        assert_eq!(render_block("a\nb\u{1}", "|", 2, 4, "", None), None);
    }

    #[test]
    fn multi_byte_text_before_and_inside_an_edit_is_kept_whole() {
        // é is two bytes, a CJK character three, an emoji four.
        let before = "# é 日本語 😀\nname: 'é😀'  # 日本\nq: |\n  é\n  日本\nr: plain é\ns: x\n";
        let after =
            "# é 日本語 😀\nname: 'é😀'  # 日本\nq: |\n  ü\n  語😀\nr: plain ü😀\ns: 日本\n";
        assert_eq!(
            edit(
                before,
                &[
                    text("q", "ü\n語😀\n"),
                    text("r", "plain ü😀"),
                    text("s", "日本")
                ]
            ),
            after
        );
        // A key with multi-byte characters.
        let before = "é:\n  日本: old # 😀\n  next: 1\n";
        assert_eq!(
            edit(
                before,
                &[
                    text("é.日本", "新"),
                    Op::Remove {
                        path: key("é.next")
                    }
                ]
            ),
            "é:\n  日本: 新 # 😀\n"
        );
    }

    #[test]
    fn an_integer_list_append_in_a_crlf_file_goes_before_the_carriage_return() {
        let before = "b:\r\n  policies:\r\n    - 101\r\n    - 102\r\n  next: 1\r\n";
        assert_eq!(
            edit(before, &[set("b.policies", Value::Ints(vec![101, 102, 9]))]),
            "b:\r\n  policies:\r\n    - 101\r\n    - 102\r\n    - 9\r\n  next: 1\r\n"
        );
    }

    #[test]
    fn the_last_item_of_a_list_can_be_replaced_or_removed() {
        let before = "policies:\n  - 101\n  - 102";
        assert_eq!(
            edit(before, &[set("policies", Value::Ints(vec![101, 103]))]),
            "policies:\n  - 101\n  - 103\n"
        );
        assert_eq!(
            edit(before, &[set("policies", Value::Ints(vec![7]))]),
            "policies:\n  - 7\n"
        );
        assert_eq!(
            edit(before, &[set("policies", Value::Ints(vec![101]))]),
            "policies:\n  - 101\n"
        );
        let before = "a:\n  policies:\n    - 1 # one\n    - 2 # two\n  next: 1\n";
        assert_eq!(
            edit(before, &[set("a.policies", Value::Ints(vec![1, 3]))]),
            "a:\n  policies:\n    - 1 # one\n    - 3\n  next: 1\n"
        );
        assert_eq!(
            edit(before, &[set("a.policies", Value::Ints(vec![3, 4]))]),
            "a:\n  policies:\n    - 3\n    - 4\n  next: 1\n"
        );
    }

    #[test]
    fn a_comment_after_a_block_scalar_that_is_indented_less_than_it_stays() {
        let before = "a:\n  q: |\n      one\n    # keep me\n  r: 1\n";
        assert_eq!(
            edit(before, &[text("a.q", "two\n")]),
            "a:\n  q: |\n      two\n    # keep me\n  r: 1\n"
        );
    }

    #[test]
    fn a_leading_empty_line_does_not_hide_an_indented_first_line() {
        let before = "a:\n  q: x\n";
        let after = edit(before, &[text("a.q", "\n  indented\nnext")]);
        let value = node::load(&after).unwrap();
        assert_eq!(
            value
                .root_node()
                .unwrap()
                .get("a")
                .unwrap()
                .get("q")
                .unwrap()
                .as_str(),
            Some("\n  indented\nnext")
        );
        assert!(after.contains("q: |"), "{after}");
    }

    #[test]
    fn a_flow_sequence_with_a_comment_inside_is_not_replaced() {
        let before = "b:\n  policies: [101, # one\n    102]\n";
        assert!(matches!(
            apply(before, &[set("b.policies", Value::Ints(vec![1]))]),
            Err(Error::Unsupported(why)) if why.contains("comment")
        ));
        // A comment after the closing bracket is outside it.
        assert_eq!(
            edit(
                "b:\n  policies: [1] # c\n",
                &[set("b.policies", Value::Ints(vec![2]))]
            ),
            "b:\n  policies: [2] # c\n"
        );
    }

    #[test]
    fn line_separators_are_written_double_quoted_in_plain_and_single_quoted_slots() {
        for before in ["q: x\n", "q: 'x'\n"] {
            for held in ["a\u{2028}b", "a\u{2029}b", "a\u{85}b", "\u{feff}a"] {
                let after = edit(before, &[text("q", held)]);
                assert!(after.starts_with("q: \""), "{after:?}");
                let value = node::load(&after).unwrap();
                assert_eq!(
                    value.root_node().unwrap().get("q").unwrap().as_str(),
                    Some(held)
                );
            }
        }
    }

    fn q_of(source: &str) -> String {
        let document = node::load(source).unwrap();
        document
            .root_node()
            .unwrap()
            .get("a")
            .unwrap()
            .get("q")
            .unwrap()
            .as_str()
            .unwrap()
            .to_owned()
    }

    #[test]
    fn a_block_scalar_with_an_indentation_indicator_can_be_rewritten_again_and_again() {
        for (header, eol) in [
            ("|2", "\n"),
            (">2", "\n"),
            ("|2-", "\n"),
            ("|2", "\r\n"),
            (">2-", "\r\n"),
        ] {
            let before =
                format!("a:{eol}  q: {header}{eol}      indented{eol}    next{eol}  r: 1{eol}");
            let first = q_of(&before);
            let a = edit(&before, &[text("a.q", "  one\ntwo\n")]);
            assert_eq!(q_of(&a), "  one\ntwo\n", "{header} {eol:?}: {a:?}");
            let b = edit(&a, &[text("a.q", " three\nfour")]);
            assert_eq!(q_of(&b), " three\nfour", "{header} {eol:?}: {b:?}");
            let c = edit(&b, &[text("a.q", "plain\n")]);
            assert_eq!(q_of(&c), "plain\n", "{header} {eol:?}");
            assert!(c.ends_with(&format!("  r: 1{eol}")), "{c:?}");
            assert!(!first.is_empty());
        }
    }

    #[test]
    fn an_explicit_indentation_indicator_bounds_the_block_at_the_keys_column_plus_it() {
        // `    next` is content (indent 4 >= 2 + 2), `  r: 1` is not.
        let before = "a:\n  q: |2\n      deep\n    next\n  r: 1\n";
        assert_eq!(q_of(before), "  deep\nnext\n");
        let after = edit(before, &[text("a.q", "x\n")]);
        // The new text needs no indicator: its first line sets the indent.
        assert_eq!(after, "a:\n  q: |\n    x\n  r: 1\n");
    }

    #[test]
    fn a_file_that_mixes_line_breaks_is_refused() {
        assert_eq!(
            apply("a: 1\r\nb: 2\n", &[text("a", "x")]),
            Err(Error::MixedLineEndings)
        );
        assert!(Error::MixedLineEndings.to_string().contains("mixes"));
        // Only LF, or only CRLF, is fine.
        assert!(apply("a: 1\nb: 2\n", &[text("a", "x")]).is_ok());
        assert!(apply("a: 1\r\nb: 2\r\n", &[text("a", "x")]).is_ok());
    }

    #[test]
    fn a_lone_carriage_return_is_a_mixed_line_ending() {
        for source in ["a: 1\r\nb: 2\r", "a: 1\rb: 2\r", "a: 1\nb: 2\r"] {
            assert_eq!(
                apply(source, &[text("a", "x")]),
                Err(Error::MixedLineEndings),
                "{source:?}"
            );
        }
    }

    #[test]
    fn an_indentation_indicator_counts_from_the_keys_column() {
        // The key is at column 2 and the indicator says 3: the content sits at
        // column 5, whatever the product of the two would be.
        let before = "a:\n  b: |3\n       old\n  c: 1\n";
        let after = "a:\n  b: |\n     new\n  c: 1\n";
        assert_eq!(edit(before, &[text("a.b", "new\n")]), after);
    }

    #[test]
    fn an_empty_block_takes_its_content_two_columns_in_from_the_key() {
        // No content line gives an indent: it is the key's column plus two.
        let before = "a:\n  b:\n    c: |\n    d: 1\n";
        let after = "a:\n  b:\n    c: |\n      new\n    d: 1\n";
        assert_eq!(edit(before, &[text("a.b.c", "new\n")]), after);
        let before = "a:\n  b:\n    c: |\n    d: 1\n";
        let after = "a:\n  b:\n    c: |-\n      new\n    d: 1\n";
        assert_eq!(edit(before, &[text("a.b.c", "new")]), after);
    }
}
