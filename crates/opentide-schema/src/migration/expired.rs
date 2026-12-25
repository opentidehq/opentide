//! The expired exclusions taken out of a rule file and of `exclusions.toml`
//! (exclusions 1.0, "The hygiene job", clean up).
//!
//! Whole lines are removed, so comments, key order and line endings of what
//! stays survive. The edited text is read again and must be the document
//! without those entries and nothing else; a list written in a form whole
//! lines cannot edit (flow style, an inline array) is refused.
//!
//! Verus: out of scope (rule 3): removes lines and compares the document read back

use std::ops::Range;

use opentide_core::json::Json;
use serde_json::Value as Plain;

use crate::configuration::merge::to_json;
use crate::node;
use crate::objects::platform::exclusion;
use crate::tree::{Node, Value};

/// What was taken out of a file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Removed {
    /// The file without the entries.
    pub text: String,
    /// Each removed entry: the platform of its block (empty for
    /// `exclusions.toml`) and its name.
    pub entries: Vec<(String, String)>,
}

/// Whether `expires` is a date before `today`: the day after `expires` is the
/// first an entry no longer applies.
pub fn expired(expires: &str, today: jiff::civil::Date) -> bool {
    exclusion::date(expires).is_some_and(|expires| expires < today)
}

/// The lines of `text`, each with its line break.
pub(super) fn lines(text: &str) -> Vec<&str> {
    text.split_inclusive('\n').collect()
}

pub(super) fn indent(line: &str) -> usize {
    line.len() - line.trim_start_matches([' ', '\t']).len()
}

pub(super) fn blank(line: &str) -> bool {
    line.trim().is_empty()
}

pub(super) fn comment(line: &str) -> bool {
    line.trim_start().starts_with('#')
}

/// The line that holds the character `index` of `text`, and the text of that
/// line before it.
fn place(text: &str, index: usize) -> (usize, &str) {
    let byte = text
        .char_indices()
        .nth(index)
        .map_or(text.len(), |(at, _)| at);
    let before = text.get(..byte).unwrap_or_default();
    let line = before.matches('\n').count();
    let prefix = before.rsplit('\n').next().unwrap_or_default();
    (line, prefix)
}

/// The lines of the block sequence item whose value starts at the character
/// `index`: from its dash to the last line indented past it.
pub(super) fn item_lines(
    text: &str,
    all: &[&str],
    index: usize,
) -> Result<Range<usize>, &'static str> {
    const FLOW: &str = "the list is not written one `- ` entry after another";
    let (mut first, prefix) = place(text, index);
    let column = if prefix.trim() == "-" {
        indent(prefix)
    } else if prefix.trim().is_empty() {
        // The dash alone on an earlier line.
        loop {
            first = first.checked_sub(1).ok_or(FLOW)?;
            let line = all.get(first).copied().unwrap_or_default();
            if line.trim() == "-" {
                break indent(line);
            }
            if !blank(line) && !comment(line) {
                return Err(FLOW);
            }
        }
    } else {
        return Err(FLOW);
    };
    Ok(first..block_end(all, first, column))
}

/// The line after the last one that belongs to what starts on line `first` at
/// `column`: the lines indented past it.
pub(super) fn block_end(all: &[&str], first: usize, column: usize) -> usize {
    let mut end = first + 1;
    for (at, line) in all.iter().enumerate().skip(first + 1) {
        if blank(line) {
            continue;
        }
        if indent(line) > column {
            end = at + 1;
        } else if !comment(line) {
            break;
        }
    }
    end
}

/// `all` without the lines of `ranges` (ascending, apart); a blank line left
/// beside another by a removal goes with it.
fn without(all: &[&str], ranges: &[Range<usize>]) -> String {
    let mut kept: Vec<&str> = Vec::with_capacity(all.len());
    let mut cut = false;
    for (at, line) in all.iter().enumerate() {
        if ranges.iter().any(|range| range.contains(&at)) {
            cut = true;
            continue;
        }
        if cut && blank(line) && kept.last().is_none_or(|last| blank(last)) {
            continue;
        }
        cut = false;
        kept.push(line);
    }
    if cut {
        while kept.last().is_some_and(|last| blank(last)) {
            kept.pop();
        }
    }
    kept.concat()
}

pub(super) fn pair<'t>(node: Node<'t>, key: &str) -> Option<(Node<'t>, Node<'t>)> {
    let Value::Map(pairs) = node.value() else {
        return None;
    };
    pairs
        .iter()
        .find(|pair| pair.key.as_str() == Some(key))
        .map(|pair| (pair.key, pair.value))
}

/// `text`, a rule file, without the exclusion entries of its blocks that
/// expired before `today`; `Ok(None)` when it holds none. A list left empty
/// goes with its key.
///
/// # Errors
///
/// Why the file is left as it is: it does not parse, or a list cannot be
/// edited by whole lines.
pub fn rule(text: &str, today: jiff::civil::Date) -> Result<Option<Removed>, String> {
    let document =
        node::load_keeping_repeated_keys(text).map_err(|error| format!("cannot parse: {error}"))?;
    let Some(root) = document.root_node() else {
        return Ok(None);
    };
    let Some((_, blocks)) = pair(root, "configurations") else {
        return Ok(None);
    };
    let Value::Map(blocks) = blocks.value() else {
        return Ok(None);
    };
    let source = document.source();
    let all = lines(source);
    let mut expected = to_json(root);
    let mut ranges = Vec::new();
    let mut entries = Vec::new();
    for block in blocks.iter() {
        let Some(platform) = block.key.as_str() else {
            continue;
        };
        let Some((key, list)) = pair(block.value, "exclusions") else {
            continue;
        };
        let Some(items) = list.items() else {
            continue;
        };
        let items: Vec<Node<'_>> = items.into_iter().collect();
        let gone: Vec<usize> = items
            .iter()
            .enumerate()
            .filter(|(_, item)| {
                pair(**item, "expires")
                    .and_then(|(_, value)| value.as_str())
                    .is_some_and(|expires| expired(expires, today))
            })
            .map(|(index, _)| index)
            .collect();
        if gone.is_empty() {
            continue;
        }
        let refuse = |reason: &str| format!("configurations.{platform}.exclusions: {reason}");
        let mut own = Vec::new();
        for index in &gone {
            let Some(item) = items.get(*index) else {
                continue;
            };
            own.push(item_lines(source, &all, item.start().index()).map_err(refuse)?);
            let name = pair(*item, "name")
                .and_then(|(_, value)| value.as_str())
                .unwrap_or_default();
            entries.push((platform.to_owned(), name.to_owned()));
        }
        let pointer = format!("/configurations/{platform}");
        if gone.len() == items.len() {
            let (line, prefix) = place(source, key.start().index());
            if !prefix.trim().is_empty() {
                return Err(refuse("the key does not start its line"));
            }
            let end = own.last().map_or(line + 1, |range| range.end);
            own.clear();
            own.push(line..end);
            if let Some(Plain::Object(map)) = expected.pointer_mut(&pointer) {
                map.remove("exclusions");
            }
        } else if let Some(Plain::Array(list)) =
            expected.pointer_mut(&format!("{pointer}/exclusions"))
        {
            for index in gone.iter().rev() {
                if *index < list.len() {
                    list.remove(*index);
                }
            }
        }
        ranges.extend(own);
    }
    if entries.is_empty() {
        return Ok(None);
    }
    ranges.sort_by_key(|range| range.start);
    let updated = without(&all, &ranges);
    let read = node::load_keeping_repeated_keys(&updated)
        .map_err(|error| format!("the edit does not parse: {error}"))?;
    if read.root_node().map(to_json) != Some(expected) {
        return Err("the expired entries cannot be removed by whole lines".to_owned());
    }
    Ok(Some(Removed {
        text: updated,
        entries,
    }))
}

/// Where every table header under `item` starts, `item`'s own included.
fn headers(item: &toml_edit::Item, found: &mut Vec<usize>) {
    let tables: Vec<&toml_edit::Table> = match item {
        toml_edit::Item::Table(table) => vec![table],
        toml_edit::Item::ArrayOfTables(array) => array.iter().collect(),
        _ => return,
    };
    for table in tables {
        found.extend(table.span().map(|span| span.start));
        for (_, inner) in table {
            headers(inner, found);
        }
    }
}

/// The `expires` of an entry of the file: a TOML date or a string.
fn written_date(entry: &toml_edit::Table) -> Option<String> {
    match entry.get("expires")?.as_value()? {
        toml_edit::Value::String(text) => Some(text.value().clone()),
        toml_edit::Value::Datetime(date) => Some(date.value().to_string()),
        _ => None,
    }
}

/// `text`, an `exclusions.toml`, without the `[[exclusions]]` entries that
/// expired before `today`; `Ok(None)` when it holds none. The comments above
/// an entry's header stay.
///
/// # Errors
///
/// Why the file is left as it is: it does not parse, or the entries are not
/// `[[exclusions]]` tables.
pub fn file(text: &str, today: jiff::civil::Date) -> Result<Option<Removed>, String> {
    let document = toml_edit::Document::parse(text).map_err(|error| error.to_string())?;
    let Some(item) = document.get("exclusions") else {
        return Ok(None);
    };
    let Some(tables) = item.as_array_of_tables() else {
        return Err("write the entries as `[[exclusions]]` tables".to_owned());
    };
    let gone: Vec<(usize, &toml_edit::Table)> = tables
        .iter()
        .enumerate()
        .filter(|(_, entry)| written_date(entry).is_some_and(|date| expired(&date, today)))
        .collect();
    if gone.is_empty() {
        return Ok(None);
    }
    // Where the headers that are not inside an entry start: the next entry,
    // or another table.
    let starts: Vec<usize> = tables
        .iter()
        .filter_map(|entry| entry.span().map(|span| span.start))
        .collect();
    let mut others = Vec::new();
    for (key, item) in document.as_table() {
        if key != "exclusions" {
            headers(item, &mut others);
        }
    }
    let all = lines(text);
    let line_of = |byte: usize| text.get(..byte).unwrap_or_default().matches('\n').count();
    let mut ranges = Vec::new();
    let mut entries = Vec::new();
    let mut expected: Json = toml::from_str(text).map_err(|error| error.to_string())?;
    for (_, entry) in &gone {
        let start = entry
            .span()
            .ok_or_else(|| "an entry has no place in the file".to_owned())?
            .start;
        let end = starts
            .iter()
            .chain(&others)
            .copied()
            .filter(|at| *at > start)
            .min()
            .map_or(all.len(), line_of);
        let first = line_of(start);
        let mut last = end;
        while last > first + 1
            && all
                .get(last - 1)
                .is_some_and(|line| blank(line) || comment(line))
        {
            last -= 1;
        }
        ranges.push(first..last);
        let name = entry
            .get("name")
            .and_then(toml_edit::Item::as_str)
            .unwrap_or_default();
        entries.push((String::new(), name.to_owned()));
    }
    if let Json::Object(document) = &mut expected
        && let Some(Json::Array(list)) = document.get_mut("exclusions")
    {
        for (index, _) in gone.iter().rev() {
            if *index < list.len() {
                list.remove(*index);
            }
        }
        if list.is_empty() {
            document.shift_remove("exclusions");
        }
    }
    let updated = without(&all, &ranges);
    let read: Json =
        toml::from_str(&updated).map_err(|error| format!("the edit does not parse: {error}"))?;
    if read != expected {
        return Err("the expired entries cannot be removed by whole lines".to_owned());
    }
    Ok(Some(Removed {
        text: updated,
        entries,
    }))
}

#[cfg(test)]
mod tests;
