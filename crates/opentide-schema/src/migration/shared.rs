//! A rule file as sharing publishes it (specifications `specs/sharing.md`
//! 1.6): without the exclusions that name `tenants`, which are one
//! organisation's own, and without the `ticket` of the others.
//!
//! The file's text is edited, not written again, so its comments, key order
//! and line endings survive. The comments above a removed entry go with it: they
//! say whose it was. The edited text is read again: it must be the document
//! without those entries and tickets, and nothing else, or the rule is refused.
//!
//! Verus: out of scope (rule 3): removes spans and compares the document read back

use std::ops::Range;

use serde_json::Value as Plain;

use super::expired::{blank, block_end, comment, indent, item_lines, lines, pair};
use crate::configuration::merge::to_json;
use crate::node::{self, CharOffsets};
use crate::tree::{Node, Value};

/// Whether the entry `item` names `tenants`.
fn scoped(item: Node<'_>) -> bool {
    pair(item, "tenants").is_some_and(|(_, value)| !matches!(value.value(), Value::Null))
}

/// One `exclusions` list: its platform, key, value and items.
type List<'t> = (&'t str, Node<'t>, Node<'t>, Vec<Node<'t>>);

/// The `exclusions` lists of the rule `root`; an error for a value that is no
/// list, where nothing says which of it is private.
fn lists(root: Node<'_>) -> Result<Vec<List<'_>>, String> {
    let Some((_, blocks)) = pair(root, "configurations") else {
        return Ok(Vec::new());
    };
    let Value::Map(blocks) = blocks.value() else {
        return Ok(Vec::new());
    };
    let mut found = Vec::new();
    for block in blocks {
        let Some((key, list)) = pair(block.value, "exclusions") else {
            continue;
        };
        if matches!(list.value(), Value::Null) {
            continue;
        }
        let platform = block.key.as_str().unwrap_or_default();
        let items = list
            .items()
            .ok_or_else(|| format!("configurations.{platform}.exclusions: not a list"))?;
        found.push((platform, key, list, items.into_iter().collect()));
    }
    Ok(found)
}

/// Whether sharing would change one of `items`.
fn private(items: &[Node<'_>]) -> bool {
    items
        .iter()
        .any(|item| scoped(*item) || pair(*item, "ticket").is_some())
}

/// A file's text and where its characters and lines are.
struct Text<'t> {
    source: &'t str,
    offsets: CharOffsets,
    lines: Vec<&'t str>,
    /// Where each line starts, and the end of the text.
    starts: Vec<usize>,
}

impl<'t> Text<'t> {
    fn new(source: &'t str) -> Self {
        let lines = lines(source);
        let mut at = 0;
        let mut starts = vec![0];
        for line in &lines {
            at += line.len();
            starts.push(at);
        }
        Self {
            source,
            offsets: CharOffsets::new(source),
            lines,
            starts,
        }
    }

    fn start(&self, node: Node<'_>) -> usize {
        self.offsets.byte(node.start().index())
    }

    /// Whether `node` is written in flow style, with `open` as its bracket.
    fn flow(&self, node: Node<'_>, open: u8) -> bool {
        self.source.as_bytes().get(self.start(node)) == Some(&open)
    }

    fn span(&self, node: Node<'_>) -> Range<usize> {
        self.start(node)..self.offsets.byte(node.end().index())
    }

    /// The line the byte `at` is on, and the text of that line before it.
    fn place(&self, at: usize) -> (usize, &'t str) {
        let line = self.starts.partition_point(|start| *start <= at) - 1;
        let start = self.starts.get(line).copied().unwrap_or_default();
        (line, self.source.get(start..at).unwrap_or_default())
    }

    fn line(&self, at: usize) -> &'t str {
        self.lines.get(at).copied().unwrap_or_default()
    }

    /// The bytes of the lines `range`.
    fn bytes(&self, range: &Range<usize>) -> Range<usize> {
        let at = |line: usize| self.starts.get(line).copied().unwrap_or(self.source.len());
        at(range.start)..at(range.end)
    }

    /// The first of the comment lines right above `line` that `takes` keeps.
    fn above(&self, line: usize, takes: impl Fn(&str) -> bool) -> usize {
        let mut first = line;
        while let Some(above) = first.checked_sub(1)
            && takes(self.line(above))
        {
            first = above;
        }
        first
    }
}

/// The bytes of the file to replace, and what with.
type Edit = (Range<usize>, String);

/// The edits of one list written one `- ` entry after another.
fn block_edits(
    text: &Text<'_>,
    key: Node<'_>,
    items: &[Node<'_>],
) -> Result<Vec<Edit>, &'static str> {
    let mut edits = Vec::new();
    let (key_line, before_key) = text.place(text.start(key));
    let mut end = key_line + 1;
    for (index, item) in items.iter().enumerate() {
        if !scoped(*item) {
            edits.extend(ticket_edit(text, *item)?);
            continue;
        }
        let own = item_lines(text.source, &text.lines, item.start().index())?;
        let column = indent(text.line(own.start));
        // A comment indented past the dash is the entry's above.
        let first = text.above(own.start, |line| {
            blank(line) || (comment(line) && (index == 0 || indent(line) <= column))
        });
        end = own.end;
        if index + 1 == items.len() {
            // Nor may the comments that close the list outlive its last entry.
            let mut at = end;
            while at < text.lines.len()
                && (blank(text.line(at))
                    || (comment(text.line(at)) && indent(text.line(at)) > before_key.len()))
            {
                at += 1;
                if comment(text.line(at - 1)) {
                    end = at;
                }
            }
        }
        edits.push((text.bytes(&(first..end)), String::new()));
    }
    if items.iter().all(|item| scoped(*item)) {
        if !blank(before_key) {
            return Err("the key does not start its line");
        }
        let first = text.above(key_line, |line| {
            comment(line) && indent(line) == before_key.len()
        });
        edits = vec![(text.bytes(&(first..end)), String::new())];
    }
    Ok(edits)
}

/// The edit that takes the `ticket` out of the entry `item`, if it has one.
fn ticket_edit(text: &Text<'_>, item: Node<'_>) -> Result<Option<Edit>, &'static str> {
    let Some((key, _)) = pair(item, "ticket") else {
        return Ok(None);
    };
    if text.flow(item, b'{') {
        return Ok(Some((text.span(item), public(item).to_string())));
    }
    let start = text.start(key);
    let (line, before) = text.place(start);
    if blank(before) {
        let end = block_end(&text.lines, line, before.len());
        return Ok(Some((text.bytes(&(line..end)), String::new())));
    }
    // `- ticket: X`: the next key takes its place after the dash.
    let Value::Map(pairs) = item.value() else {
        return Ok(None);
    };
    let next = pairs
        .iter()
        .map(|pair| text.start(pair.key))
        .filter(|at| *at > start)
        .min()
        .ok_or("an entry holds nothing but its `ticket`")?;
    Ok(Some((start..next, String::new())))
}

/// The entry `item` without its `ticket`.
fn public(item: Node<'_>) -> Plain {
    let mut entry = to_json(item);
    if let Plain::Object(fields) = &mut entry {
        fields.remove("ticket");
    }
    entry
}

/// `text`, a rule file, as sharing publishes it; `Ok(None)` when that is the
/// file as it is.
///
/// A block list left empty goes with its key. A list in flow style
/// (`[{name: a}, ...]`) is written again, on one line.
///
/// # Errors
///
/// Why the rule cannot be shared: it does not parse, or an entry cannot be
/// taken out of its text.
pub fn rule(text: &str) -> Result<Option<String>, String> {
    let bom = if text.starts_with('\u{feff}') {
        "\u{feff}"
    } else {
        ""
    };
    let document = node::load(text).map_err(|error| format!("cannot parse: {error}"))?;
    let Some(root) = document.root_node() else {
        return Ok(None);
    };
    let found = lists(root)?;
    if !found.iter().any(|(.., items)| private(items)) {
        return Ok(None);
    }
    let text = Text::new(document.source());
    let mut expected = to_json(root);
    let mut edits = Vec::new();
    for (platform, key, list, items) in &found {
        if !private(items) {
            continue;
        }
        let kept: Vec<Plain> = items
            .iter()
            .filter(|item| !scoped(**item))
            .map(|item| public(*item))
            .collect();
        let flow = text.flow(*list, b'[');
        let gone = kept.is_empty() && !flow;
        let kept = Plain::Array(kept);
        if flow {
            edits.push((text.span(*list), kept.to_string()));
        } else {
            edits.extend(
                block_edits(&text, *key, items)
                    .map_err(|reason| format!("configurations.{platform}.exclusions: {reason}"))?,
            );
        }
        let block = expected
            .get_mut("configurations")
            .and_then(|blocks| blocks.get_mut(*platform))
            .and_then(Plain::as_object_mut);
        if let Some(block) = block {
            if gone {
                block.remove("exclusions");
            } else {
                block.insert("exclusions".to_owned(), kept);
            }
        }
    }
    edits.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
    let mut updated = text.source.to_owned();
    for (range, with) in edits {
        // Two edits that overlap, or a span off the text, leave an entry in.
        if updated.get(range.clone()).is_none() {
            return Err(NOT_REMOVED.to_owned());
        }
        updated.replace_range(range, &with);
    }
    let read = node::load(&updated).map_err(|error| format!("{NOT_REMOVED}: {error}"))?;
    let clean = read.root_node().is_some_and(|root| {
        to_json(root) == expected
            && lists(root).is_ok_and(|found| !found.iter().any(|(.., items)| private(items)))
    });
    if !clean {
        return Err(NOT_REMOVED.to_owned());
    }
    Ok(Some(format!("{bom}{updated}")))
}

const NOT_REMOVED: &str = "the exclusions that name `tenants`, or a `ticket`, cannot be taken out of the file as it is written";

#[cfg(test)]
mod tests;
