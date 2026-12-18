//! Indent-based YAML cursor path for Tide objects (no serde at the caret).

use opentide_core::ByteSpan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct YamlCursor {
    /// Mapping path from the document root to the current key (inclusive when
    /// the caret is on a key or its value).
    pub path: Vec<String>,
    /// Immediate parent mapping key; empty string means document root.
    pub parent: String,
    /// Full parent path (`configurations.sentinel`), empty at the document root.
    /// Sibling keys are grouped by this path, not by the immediate key name.
    pub parent_path: String,
    pub current_key: Option<String>,
    pub on_key: bool,
    pub value: Option<String>,
    pub siblings: Vec<String>,
    pub in_list: bool,
    /// Sequence element under `parent_path`. Mapping keys use 0.
    /// A new `-` item increments this so siblings do not leak across elements.
    pub item_scope: u32,
}

impl YamlCursor {
    /// Path of the mapping whose keys should be completed.
    pub fn container_path(&self) -> String {
        if self.current_key.is_some() {
            let mut parts = self.path.clone();
            parts.pop();
            parts.join(".")
        } else {
            self.path.join(".")
        }
    }

    /// Path of the field under the caret (key or its value).
    pub fn field_path(&self) -> String {
        self.path.join(".")
    }
}

fn is_key_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '&' | '-')
}

fn line_indent(line: &str) -> usize {
    line.bytes().take_while(|b| *b == b' ').count()
}

fn strip_comment(body: &str) -> &str {
    if let Some((before, _)) = body.split_once('#')
        && !before.contains('"')
        && !before.contains('\'')
    {
        return before.trim_end();
    }
    body.trim_end()
}

/// `source` split after each line break (`\n`, `\r\n` or a lone `\r`: LSP 3.17's
/// lines, the YAML marks' too), each line with its break; like
/// `split_inclusive`, no empty line after a final break.
pub(crate) fn lines_inclusive(source: &str) -> impl Iterator<Item = &str> {
    let mut from = 0;
    std::iter::from_fn(move || {
        if from >= source.len() {
            return None;
        }
        let (_, next) = opentide_core::text::next_line(source, from);
        let line = source.get(from..next)?;
        from = next;
        Some(line)
    })
}

fn line_contains(offset: usize, line_start: usize, line_end: usize, raw: &str) -> bool {
    if raw.ends_with(['\n', '\r']) {
        offset >= line_start && offset < line_end
    } else {
        offset >= line_start && offset <= line_end
    }
}

/// Locate the YAML mapping path covering `offset`.
pub fn yaml_cursor(source: &str, offset: usize) -> YamlCursor {
    let offset = offset.min(source.len());
    let mut stack: Vec<Frame> = Vec::new();
    let mut siblings_by_parent: Vec<(String, u32, String)> = Vec::new();
    let mut item_gen: std::collections::BTreeMap<String, u32> = std::collections::BTreeMap::new();
    let mut block_indent: Option<usize> = None;
    let mut found: Option<YamlCursor> = None;
    let mut last: YamlCursor = YamlCursor {
        path: Vec::new(),
        parent: String::new(),
        parent_path: String::new(),
        current_key: None,
        on_key: false,
        value: None,
        siblings: Vec::new(),
        in_list: false,
        item_scope: 0,
    };

    let mut byte = 0usize;
    for raw in lines_inclusive(source) {
        let line_start = byte;
        let line_end = byte + raw.len();
        byte = line_end;
        let on_line = line_contains(offset, line_start, line_end, raw);
        let body = raw.trim_end_matches(['\n', '\r']);
        let indent = line_indent(body);
        let trimmed = strip_comment(body.trim());

        if let Some(bi) = block_indent {
            if trimmed.is_empty() || indent > bi {
                if on_line && found.is_none() {
                    found = Some(last.clone());
                }
                continue;
            }
            block_indent = None;
        }

        if trimmed.is_empty() || trimmed.starts_with('#') {
            if on_line && found.is_none() {
                pop_closed(&mut stack, indent, false);
                let parent_path = frame_path(&stack);
                let scope = item_gen.get(&parent_path).copied().unwrap_or(0);
                last = cursor_from_stack(&stack, None, false, None, false, scope);
                found = Some(last.clone());
            }
            continue;
        }

        let list_body = sequence_content(body);
        let in_list = list_body.is_some();
        // A sequence item may sit at the same column as the key that opened it
        // (`searches:\n- purpose:`). That key stays. Keys opened by the previous
        // `-` item, including block scalars, close.
        pop_closed(&mut stack, indent, in_list);

        let parent_path = frame_path(&stack);
        let mut scope = item_gen.get(&parent_path).copied().unwrap_or(0);
        if in_list {
            scope += 1;
            item_gen.insert(parent_path.clone(), scope);
        }
        let content = list_body.unwrap_or(trimmed);
        let content_offset = if content.is_empty() {
            indent + 1
        } else {
            body.find(content).unwrap_or(indent)
        };

        if let Some((key, value, key_rel, _value_rel)) = parse_key_value(content) {
            let key_start = line_start + content_offset + key_rel;
            let key_end = key_start + key.len();
            siblings_by_parent.push((parent_path, scope, key.clone()));
            let is_block = matches!(value.as_str(), "|" | "|-" | "|+" | ">" | ">-" | ">+");
            if is_block {
                block_indent = Some(indent);
            }
            let on_key = on_line && offset < key_end;
            last = cursor_from_stack(
                &stack,
                Some(key.clone()),
                on_key,
                if on_key { None } else { Some(value.clone()) },
                in_list,
                scope,
            );
            if on_line && found.is_none() {
                found = Some(last.clone());
            }
            if value.is_empty() || is_block {
                stack.push(Frame {
                    indent,
                    key,
                    from_item: in_list,
                });
            }
        } else if on_line
            && found.is_none()
            && let Some(cursor) = bare_line_cursor(&stack, content, in_list, scope)
        {
            last = cursor;
            found = Some(last.clone());
        }
    }
    finish(found.unwrap_or(last), &siblings_by_parent)
}

/// The cursor on a line that is not a `key: value` pair: a bare sequence
/// item, or a key being typed.
fn bare_line_cursor(
    stack: &[Frame],
    content: &str,
    in_list: bool,
    scope: u32,
) -> Option<YamlCursor> {
    if in_list {
        Some(cursor_from_stack(
            stack,
            None,
            false,
            Some(content.to_string()),
            true,
            scope,
        ))
    } else if content.chars().all(is_key_char) {
        Some(cursor_from_stack(
            stack,
            Some(content.to_string()),
            true,
            None,
            in_list,
            scope,
        ))
    } else {
        None
    }
}

struct Frame {
    indent: usize,
    key: String,
    from_item: bool,
}

fn frame_path(stack: &[Frame]) -> String {
    stack
        .iter()
        .map(|frame| frame.key.as_str())
        .collect::<Vec<_>>()
        .join(".")
}

/// Content after a block-sequence marker, if this line is one.
/// `  - ` and `  -` are items. `-purpose` is not.
fn sequence_content(body: &str) -> Option<&str> {
    let indent = line_indent(body);
    let rest = body.get(indent..)?;
    let rest = rest.strip_prefix('-')?;
    if rest.is_empty() || rest.chars().all(|c| c == ' ' || c == '\t') {
        return Some("");
    }
    if rest.starts_with(' ') || rest.starts_with('\t') {
        return Some(rest.trim_start());
    }
    None
}

fn pop_closed(stack: &mut Vec<Frame>, indent: usize, in_list: bool) {
    while stack.last().is_some_and(|frame| {
        if in_list {
            frame.indent > indent || (frame.indent == indent && frame.from_item)
        } else {
            frame.indent >= indent
        }
    }) {
        stack.pop();
    }
}

fn parse_key_value(content: &str) -> Option<(String, String, usize, usize)> {
    let (key, rest) = content.split_once(':')?;
    if key.is_empty() || !key.chars().all(is_key_char) {
        return None;
    }
    let after = rest.trim_start();
    let value_rel = key.len() + 1 + (rest.len() - after.len());
    Some((key.to_string(), after.to_string(), 0, value_rel))
}

fn cursor_from_stack(
    stack: &[Frame],
    current_key: Option<String>,
    on_key: bool,
    value: Option<String>,
    in_list: bool,
    item_scope: u32,
) -> YamlCursor {
    let parent = stack
        .last()
        .map(|frame| frame.key.clone())
        .unwrap_or_default();
    let parent_path = frame_path(stack);
    let mut path: Vec<String> = stack.iter().map(|frame| frame.key.clone()).collect();
    if let Some(k) = &current_key {
        path.push(k.clone());
    }
    YamlCursor {
        path,
        parent,
        parent_path,
        current_key,
        on_key,
        value,
        siblings: Vec::new(),
        in_list,
        item_scope,
    }
}

fn finish(mut cursor: YamlCursor, siblings_by_parent: &[(String, u32, String)]) -> YamlCursor {
    let mut seen = std::collections::BTreeSet::new();
    cursor.siblings = siblings_by_parent
        .iter()
        .filter(|(parent, scope, _)| *parent == cursor.parent_path && *scope == cursor.item_scope)
        .map(|(_, _, key)| key.clone())
        .filter(|key| seen.insert(key.clone()))
        .collect();
    cursor
}

/// Byte span of the first occurrence of `uuid` in `source`.
pub fn uuid_span(source: &str, uuid: &str) -> Option<ByteSpan> {
    // The UUID in any case (RFC 0011): the ASCII fold keeps every byte offset.
    let idx = source
        .find(uuid)
        .or_else(|| {
            opentide_core::ids::fold_case(source)
                .find(opentide_core::ids::fold_case(uuid).as_ref())
        })?;
    Some(ByteSpan::new(idx, idx + uuid.len()))
}

/// Schema id from `metadata.schema` (`rule::1.0` → `rule`).
/// The object's schema id (`rule::1.1`) from its first `schema:` line, or an
/// empty string. Catalog lookups resolve it to its revision's fields.
pub fn document_schema_id(source: &str) -> String {
    for raw in opentide_core::text::lines(source) {
        let t = raw.trim();
        if let Some(rest) = t.strip_prefix("schema:") {
            let v = rest.split_whitespace().next().unwrap_or("");
            let v = v.trim_matches(|c| c == '"' || c == '\'');
            if v.contains("::") {
                return v.to_string();
            }
        }
    }
    String::new()
}

/// The span of the key at mapping `path` (`["metadata", "reviewed"]`), in
/// block-style YAML. Comment lines and block scalars are skipped, so a
/// commented-out template key (`#reviewed:`) is never taken for the real one.
/// List items do not count in the path: the first item holding the key wins.
/// [`key_span_in`] names the item.
pub fn key_span(source: &str, path: &[&str]) -> Option<ByteSpan> {
    let steps: Vec<(&str, Option<usize>)> = path.iter().map(|key| (*key, None)).collect();
    key_span_in(source, &steps)
}

/// [`key_span`], where a step can name the item of the list its key holds:
/// `[("objective", None), ("signals", Some(1)), ("severity", None)]` is the
/// `severity` of the second signal. A step with `None` takes any item.
///
/// Keys are plain (any character, non-ASCII included) or quoted; a key in a
/// flow mapping (`{a: 1}`) has no span.
pub fn key_span_in(source: &str, path: &[(&str, Option<usize>)]) -> Option<ByteSpan> {
    if path.is_empty() {
        return None;
    }
    // Each open key: its column, its name, and how many items of the list it
    // holds have started (`None` before the first).
    let mut stack: Vec<(usize, String, Option<usize>)> = Vec::new();
    let mut block: Option<usize> = None;
    let mut offset = 0;
    for raw in lines_inclusive(source) {
        let start = offset;
        offset += raw.len();
        let line = raw.trim_end_matches(['\n', '\r']);
        let indent = line_indent(line);
        let body = line.trim_start_matches(' ');
        if body.is_empty() {
            continue;
        }
        if let Some(owner) = block {
            if indent > owner {
                continue;
            }
            block = None;
        }
        if body.starts_with('#') {
            continue;
        }
        // `- key: value` puts the key after the dash; each dash starts an item
        // of the list the nearest key at or left of it holds.
        let mut column = indent;
        let mut content = body;
        while let Some(rest) = content.strip_prefix('-') {
            if !(rest.is_empty() || rest.starts_with(' ')) {
                break;
            }
            while stack.last().is_some_and(|(depth, _, _)| *depth > column) {
                stack.pop();
            }
            if let Some((_, _, items)) = stack.last_mut() {
                *items = Some(items.map_or(0, |n| n + 1));
            }
            let trimmed = rest.trim_start();
            column += content.len() - trimmed.len();
            content = trimmed;
        }
        let Some((key, key_start, key_len, after)) = mapping_key(content) else {
            continue;
        };
        while stack.last().is_some_and(|(depth, _, _)| *depth >= column) {
            stack.pop();
        }
        if stack.len() + 1 == path.len()
            && stack
                .iter()
                .zip(path)
                .all(|((_, name, items), (want, item))| {
                    name == want && item.is_none_or(|item| *items == Some(item))
                })
            && key == path[path.len() - 1].0
        {
            let from = start + column + key_start;
            return Some(ByteSpan::new(from, from + key_len));
        }
        let value = strip_comment(after).trim();
        if value.starts_with('|') || value.starts_with('>') {
            block = Some(column);
        }
        stack.push((column, key, None));
    }
    None
}

/// The mapping key `content` starts with: its name (unquoted), where its
/// token starts and how long it is, and the text after the colon.
pub(crate) fn mapping_key(content: &str) -> Option<(String, usize, usize, &str)> {
    let mut chars = content.chars();
    let first = chars.next()?;
    if first == '"' || first == '\'' {
        let (name, rest) = chars.as_str().split_once(first)?;
        let after = rest.strip_prefix(':')?;
        if !(after.is_empty() || after.starts_with(' ')) {
            return None;
        }
        // The token is the name between its two one-byte quotes.
        return Some((name.to_string(), 0, name.len() + 2, after));
    }
    // A flow collection, an alias, a tag or a block scalar is not a key.
    if matches!(
        first,
        '[' | '{' | '*' | '!' | '|' | '>' | '?' | '%' | '@' | '`' | '#'
    ) {
        return None;
    }
    // A space is one byte, and no byte of a multi-byte character is one.
    let colon = content
        .char_indices()
        .find(|(i, c)| *c == ':' && matches!(content.as_bytes().get(i + 1), None | Some(b' ')))
        .map(|(i, _)| i)?;
    #[expect(
        clippy::string_slice,
        reason = "`colon` is the `char_indices` offset of a one-byte `:`, so it and the \
                  byte after it are char boundaries"
    )]
    let (key, after) = (&content[..colon], &content[colon + 1..]);
    let key = key.trim_end();
    if key.is_empty() {
        return None;
    }
    Some((key.to_string(), 0, key.len(), after))
}

#[cfg(test)]
mod tests {
    use super::*;

    const RULE: &str = r#"name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  tlp: clear
description: |
  hello
configurations:
  sentinel:
    query: |
      SecurityEvent
"#;

    #[test]
    fn a_uuid_span_is_found_in_any_case_and_as_written_first() {
        let source = "detection_model: 0000ABCD\nuuid: 0000abcd\n";
        // As written first, else in any other case (RFC 0011): the offsets are the source's.
        assert_eq!(uuid_span(source, "0000abcd").unwrap().start, 32);
        assert_eq!(uuid_span(source, "0000ABCD").unwrap().start, 17);
        let upper = "detection_model: 0000ABCD\n";
        let span = uuid_span(upper, "0000abcd").unwrap();
        assert_eq!(upper.get(span.start..span.end), Some("0000ABCD"));
        assert!(uuid_span(upper, "0000abce").is_none());
    }

    #[test]
    fn path_on_metadata_key() {
        let off = RULE.find("uuid:").unwrap();
        let c = yaml_cursor(RULE, off);
        assert_eq!(c.parent, "metadata");
        assert_eq!(c.parent_path, "metadata");
        assert_eq!(c.field_path(), "metadata.uuid");
        assert_eq!(c.current_key.as_deref(), Some("uuid"));
        assert!(c.on_key);
        assert!(c.siblings.contains(&"schema".into()), "{:?}", c.siblings);
    }

    #[test]
    fn path_on_tlp_value() {
        let off = RULE.find("clear").unwrap();
        let c = yaml_cursor(RULE, off);
        assert_eq!(c.current_key.as_deref(), Some("tlp"));
        assert!(!c.on_key);
        assert_eq!(c.value.as_deref(), Some("clear"));
    }

    #[test]
    fn path_inside_metadata_block() {
        let off = RULE.find("  tlp:").unwrap();
        let c = yaml_cursor(RULE, off);
        assert_eq!(c.parent, "metadata");
    }

    #[test]
    fn path_on_root_description() {
        let off = RULE.find("description:").unwrap();
        let c = yaml_cursor(RULE, off);
        assert_eq!(c.parent, "");
        assert_eq!(c.current_key.as_deref(), Some("description"));
        assert!(c.on_key);
    }

    #[test]
    fn path_inside_description_block_keeps_current_key() {
        let off = RULE.find("  hello").unwrap();
        let c = yaml_cursor(RULE, off);
        assert_eq!(c.current_key.as_deref(), Some("description"));
        assert!(!c.on_key);
    }

    #[test]
    fn list_item_keeps_same_indent_sequence_key() {
        let src = "threat:\n  impact:\n  - Nuisance\n";
        let off = src.find("Nuisance").unwrap();
        let c = yaml_cursor(src, off);
        assert!(c.in_list);
        assert_eq!(c.field_path(), "threat.impact");
        assert_eq!(c.parent_path, "threat.impact");
    }

    #[test]
    fn empty_sequence_marker_is_not_a_key() {
        let src = "threat:\n  impact:\n  - \n";
        let off = src.find("- ").unwrap() + 2;
        let c = yaml_cursor(src, off);
        assert!(c.in_list, "{c:?}");
        assert_eq!(c.field_path(), "threat.impact");
        assert!(c.current_key.is_none(), "{c:?}");
    }

    #[test]
    fn next_sequence_item_does_not_inherit_previous_keys() {
        let src = "response:\n  procedure:\n    searches:\n    - purpose: first\n      system: microsoft_defender\n    - \n";
        let off = src.rfind("- ").unwrap() + 2;
        let c = yaml_cursor(src, off);
        assert_eq!(c.field_path(), "response.procedure.searches");
        assert!(c.current_key.is_none(), "{c:?}");
        assert!(
            !c.siblings
                .iter()
                .any(|key| key == "purpose" || key == "system"),
            "{:?}",
            c.siblings
        );
    }

    #[test]
    fn block_scalar_on_dash_does_not_swallow_next_item() {
        let src = "response:\n  procedure:\n    searches:\n    - query: |-\n        DeviceNetworkEvents\n    - purpose: next\n";
        let off = src.find("purpose:").unwrap();
        let c = yaml_cursor(src, off);
        assert_eq!(c.field_path(), "response.procedure.searches.purpose");
    }

    #[test]
    fn key_span_finds_the_real_key_by_path() {
        let source = "a:\n  #b: commented\n  c: |\n    b: inside a block\n  b: real\nlist:\n  - x: 1\n    b: item\n";
        let at = |path: &[&str]| {
            key_span(source, path).map(|span| source.get(span.start..span.end).unwrap())
        };
        let span = key_span(source, &["a", "b"]).expect("a.b");
        assert_eq!(source.get(span.start..span.end), Some("b"));
        assert_eq!(source.get(..span.start).unwrap().matches('\n').count(), 4);
        assert_eq!(at(&["list", "b"]), Some("b"));
        assert_eq!(at(&["list", "x"]), Some("x"));
        assert_eq!(at(&["b"]), None);
        assert_eq!(at(&[]), None);
    }

    #[test]
    fn the_document_schema_id_is_the_whole_id() {
        assert_eq!(document_schema_id(RULE), "rule::1.0");
        assert_eq!(
            document_schema_id("metadata:\n  schema: \"rule::1.1\"  # note\n"),
            "rule::1.1"
        );
        assert_eq!(document_schema_id("name: x\n"), "");
    }

    /// #1946: keys, values and comments with multi-byte characters.
    #[test]
    fn keys_and_values_with_multi_byte_text() {
        assert_eq!(strip_comment("é: 😀 # é"), "é: 😀");
        assert_eq!(strip_comment("é: \"😀 # é\""), "é: \"😀 # é\"");
        assert_eq!(
            parse_key_value("key:  é😀"),
            Some(("key".into(), "é😀".into(), 0, 6))
        );
        assert_eq!(parse_key_value("clé: x"), None);
        assert_eq!(mapping_key("\"é😀\": x"), Some(("é😀".into(), 0, 8, " x")));
        assert_eq!(mapping_key("é:😀: x"), Some(("é:😀".into(), 0, 7, " x")));
        assert_eq!(mapping_key("'é😀: x"), None);
        let source = "é😀:\n  clé: 1\n  liste:\n    - 😀: 2\n";
        let span = key_span(source, &["é😀", "liste", "😀"]).unwrap();
        assert_eq!(source.get(span.start..span.end), Some("😀"));
        let span = key_span(source, &["é😀", "clé"]).unwrap();
        assert_eq!(source.get(span.start..span.end), Some("clé"));
        let cursor = yaml_cursor("name: é😀 # é\n", 8);
        assert_eq!(cursor.value.as_deref(), Some("é😀"));
    }

    /// #3359: the cursor, the key spans and the schema id read lines as LSP
    /// 3.17 does: a document whose lines end in a lone `\r` (or `\r\n`) gives
    /// what the same document with `\n` gives, at every offset.
    #[test]
    fn lines_ending_in_cr_read_as_lines() {
        for break_ in ["\r", "\r\n"] {
            let text = RULE.replace('\n', break_);
            // Offsets move by one byte per `\r\n`: compare line by line.
            for (at, _) in RULE.char_indices() {
                let crlf_at =
                    at + RULE.bytes().take(at).filter(|b| *b == b'\n').count() * (break_.len() - 1);
                assert_eq!(
                    yaml_cursor(&text, crlf_at),
                    yaml_cursor(RULE, at),
                    "{break_:?} at {at}"
                );
            }
            assert_eq!(document_schema_id(&text), "rule::1.0", "{break_:?}");
            let span = key_span(&text, &["configurations", "sentinel", "query"]).unwrap();
            assert_eq!(text.get(span.start..span.end), Some("query"), "{break_:?}");
            let span = key_span(&text, &["metadata", "tlp"]).unwrap();
            assert_eq!(text.get(span.start..span.end), Some("tlp"), "{break_:?}");
        }
    }

    /// `lines_inclusive` keeps each line's break and has no empty last line.
    #[test]
    fn lines_inclusive_keeps_the_breaks() {
        let got: Vec<&str> = lines_inclusive("a\rb\r\nc\n\nd").collect();
        assert_eq!(got, ["a\r", "b\r\n", "c\n", "\n", "d"]);
        assert_eq!(lines_inclusive("").count(), 0);
        assert_eq!(lines_inclusive("a\r").count(), 1);
    }
}
