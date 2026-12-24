//! YARA in Tide objects (yara-1.0; harfanglab-1.0 1.2, bitdefender-1.0).
//!
//! Two shapes reach the YARA engine:
//!
//! - **`signature`**: `configurations.{harfanglab,bitdefender}.yara.signature`,
//!   a whole YARA text, analysed as it is written under the platform's profile
//!   (an ordinary one-scalar injection, [`crate::tide::injection`]);
//! - **the decomposed HarfangLab form**: `yara.strings`, `yara.condition` and
//!   `yara.imports` are assembled into the one rule HarfangLab's deploy
//!   builds: the `import` lines, `rule <name> {`, the generated meta, and
//!   each body, trimmed once at its start and end, with every one of its
//!   lines then indented by eight spaces (an inner line keeps its own
//!   leading blanks). The bodies keep a map
//!   to their own scalar, so a finding lands where it is written; the text
//!   deploy generates is marked synthetic.
//!
//! The block's constraint codes (`harfanglab_rule_kind`, `_yara_form`,
//! `_yara_section_header`, `_yara_import`, `_yara_rule_name`) are the
//! model's (`opentide_schema::objects::platform::harfanglab::yara`), which
//! `opentide validate` and the editor report on the block; the engine's
//! finding for the same fault gives way ([`on_assembled`]).
//!
//! What a YAML loader gives deploy is read with the workspace's one YAML
//! reader ([`crate::tide::yaml`]).

use crate::tide::parts;
use crate::tide::repair::note_repair;
use crate::tide::yaml::{YamlNode, number_text};
use crate::tide::yaml_scalar::{Scalar, YamlKey, scalar_at};
use crate::tide::{InjectedQuery, ScalarStyle};
use opentide_core::json::Json;
use opentide_core::tree::{Node, NodeRef, Value};
// A string inside a YARA `meta` value, as the compiler writes it.
use opentide_core::yara::escape_string as escape;
use opentide_core::{ByteSpan, Diagnostic, LanguageId, codes};
use opentide_schema::objects::platform::harfanglab::yara::{
    derived_rule_name, file_context, os_systems, rule_name_problem,
};

/// harfanglab-1.0 `SCORE_OVERRIDE_MAP`.
const SCORES: &[(&str, &str)] = &[
    ("Informational", "10"),
    ("Low", "30"),
    ("Medium", "50"),
    ("High", "70"),
    ("Critical", "90"),
];

/// The assembled text and its map, built part by part: the proved
/// [`parts::Builder`] (a byte of the map for each byte of the text; parts
/// that are in order, disjoint and cover the text) and the source bytes of
/// the sequence items written into it.
pub(crate) struct Builder {
    pub(crate) core: parts::Builder,
    /// Where the sequence items written into the text start in the source,
    /// for the escapes they decode ([`escapes_of`]).
    pub(crate) items: Vec<usize>,
}

impl Builder {
    pub(crate) fn synthetic(&mut self, s: &str, host: usize, path: &[String]) {
        self.core = std::mem::take(&mut self.core).synthetic(s, host, path);
    }

    pub(crate) fn push(&mut self, s: &str, map: &[usize], path: &[String], synthetic: bool) {
        debug_assert_eq!(s.len(), map.len(), "{s:?}");
        self.core = std::mem::take(&mut self.core).push(s, map, path, synthetic);
    }
}

/// The deployer's `SEVERITY_TO_SCORE` (and `SCORE_OVERRIDE_MAP`, the same
/// table): `response.alert_severity` when `meta.score` names none.
fn score_of(value: &str) -> Option<&'static str> {
    SCORES.iter().find(|(k, _)| *k == value).map(|(_, v)| *v)
}

/// The HarfangLab confidence label of a confidence text: `Weak` and `Strong`
/// map to `weak` and `strong`, anything else to `moderate`.
fn confidence_of(value: &str) -> &'static str {
    match value {
        "Weak" => "weak",
        "Strong" => "strong",
        _ => "moderate",
    }
}

pub(crate) fn path(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|p| p.to_string()).collect()
}

pub(crate) fn find<'a>(keys: &'a [YamlKey], p: &[&str]) -> Option<&'a YamlKey> {
    keys.iter().find(|k| k.path_is(p))
}

/// A scalar's value as a YAML loader gives it to deploy.
fn deployed_text(source: &str, keys: &[YamlKey], p: &[&str]) -> Option<String> {
    let key = find(keys, p)?;
    let at = key.scalar?;
    Some(chomped(source, at, scalar_at(source, at, key.column)?))
}

/// The value of the scalar at `at`, which [`scalar_at`] read as `scalar`,
/// with the final line breaks [`scalar_at`] leaves out of a block scalar:
/// chomping decides them: clip (`|`) keeps one, strip (`|-`) none, keep
/// (`|+`) every one, including the empty lines after the text.
pub(crate) fn chomped(source: &str, at: usize, scalar: Scalar) -> String {
    let last_mapped = scalar.map().last().copied();
    let mut text = scalar.into_text();
    // `scalar_at` read a scalar at `at`: a char boundary.
    debug_assert!(source.is_char_boundary(at), "{at}");
    let tail = source.get(at..).unwrap_or_default();
    // The header token: `|` or `>`, then indicators up to a blank or comment.
    let header: String = tail
        .chars()
        .take_while(|c| !c.is_whitespace() && *c != '#')
        .collect();
    let Some(indicators) = header.strip_prefix(['|', '>']) else {
        return text;
    };
    if text.is_empty() || indicators.contains('-') {
        return text;
    }
    text.push('\n');
    if indicators.contains('+') {
        // Every empty line after the last line of text, up to the next
        // line with text (less indented: the scalar has ended) or the end.
        // `last` is the source byte of the text's last byte: inside a
        // multi-byte character when the text ends with one.
        let last = last_mapped.unwrap_or(at);
        // A line ends at `\n`, `\r\n` or a lone `\r` (YAML 1.2 5.4).
        let mut offset = 0;
        loop {
            let start = at + offset;
            let (end, next) = opentide_core::text::next_line(tail, offset);
            let line = tail.get(offset..end).unwrap_or_default();
            let last_line = end == next;
            offset = next;
            if start > last {
                if !line.trim().is_empty() || last_line {
                    break;
                }
                text.push('\n');
            } else if last_line {
                break;
            }
        }
    }
    text
}

/// [`chomped`] with its source map: the line breaks chomping keeps are at the
/// last byte of the text.
fn chomped_in_place(source: &str, at: usize, scalar: Scalar) -> (String, Vec<usize>) {
    let mut map = scalar.map().to_vec();
    let text = chomped(source, at, scalar);
    let last = map.last().copied().unwrap_or(at);
    map.resize(text.len(), last);
    (text, map)
}

/// `text` as [`escape`] writes it, with the source byte of each byte of the
/// result: an escape stands at the byte of the character it writes. The
/// escape works on one character at a time, so the characters' escapes side
/// by side are the text's.
fn escaped_in_place(text: &str, map: &[usize]) -> (String, Vec<usize>) {
    let mut out = String::with_capacity(text.len());
    let mut places = Vec::with_capacity(text.len());
    for (offset, c) in text.char_indices() {
        let place = map_range(map, offset, c.len_utf8());
        let written = escape(c.encode_utf8(&mut [0; 4]));
        if written.len() == place.len() {
            places.extend_from_slice(place);
        } else {
            let at = place.first().or(map.last()).copied().unwrap_or(0);
            places.resize(places.len() + written.len(), at);
        }
        out.push_str(&written);
    }
    (out, places)
}

fn text_of(source: &str, keys: &[YamlKey], p: &[&str]) -> Option<String> {
    let key = find(keys, p)?;
    scalar_at(source, key.scalar?, key.column).map(Scalar::into_text)
}

/// `p` as the `&str` path the lookups take.
fn strs(p: &[String]) -> Vec<&str> {
    p.iter().map(String::as_str).collect()
}

/// One item of a sequence deploy reads.
pub(crate) struct Item {
    /// The value as deploy's YAML loader gives it.
    pub(crate) text: String,
    /// The source byte of each byte of `text`: exact where the item reads
    /// in place, else every byte at the item's start.
    pub(crate) map: Vec<usize>,
    /// `p.0`, `p.1`, ...
    pub(crate) path: Vec<String>,
    /// Where the item starts in the source.
    pub(crate) start: usize,
}

/// The document as deploy's YAML loader reads it, when it is valid YAML.
pub(crate) fn document(source: &str) -> Option<NodeRef> {
    crate::tide::yaml::parse(source)
}

/// The value at `p` in `doc`; a list index is a path component too.
pub(crate) fn value_at<'a>(doc: Node<'a>, p: &[&str]) -> Option<Node<'a>> {
    p.iter().try_fold(doc, |v, k| match v.value() {
        Value::Seq(items) => items.get(k.parse::<usize>().ok()?),
        Value::Map(_) => v.get(k),
        _ => None,
    })
}

/// The scalar items of the sequence at `p`, as deploy reads them.
///
/// The values are the YAML loader's (`doc`, read as deploy reads it), so
/// comments, folded lines, escapes and chomping decode as deploy decodes
/// them, and an empty item stays an item. The source maps come from reading
/// the items in place, a block sequence (`- pe`) or a flow one
/// (`[pe, "a,b"]`); an item read differently maps to its start.
pub(crate) fn items(
    keys: &[YamlKey],
    source: &str,
    doc: Option<Node<'_>>,
    p: &[&str],
) -> Vec<Item> {
    let raw = raw_items(keys, source, p);
    let item = |index: usize, text: String| {
        let mut item_path = path(p);
        item_path.push(index.to_string());
        let at = raw.get(index);
        let map = match at {
            Some(r) if r.0 == text => r.1.clone(),
            Some(r) => vec![r.2; text.len()],
            None => vec![find(keys, p).map_or(0, |k| k.key_start); text.len()],
        };
        let start = at.map_or_else(|| map.first().copied().unwrap_or(0), |r| r.2);
        Item {
            text,
            map,
            path: item_path,
            start,
        }
    };
    let Some(doc) = doc else {
        // Not valid YAML, which deploy cannot load: the items as they read in place.
        return (0..raw.len())
            .filter(|&i| raw[i].3)
            .map(|i| item(i, raw[i].0.clone()))
            .collect();
    };
    let Some(values) = value_at(doc, p).and_then(|v| v.as_sequence()) else {
        return Vec::new();
    };
    values
        .iter()
        .enumerate()
        .filter_map(|(i, v)| {
            let text = match v.value() {
                Value::Str(s) | Value::Datetime(s) => s.to_owned(),
                value @ (Value::Int(_) | Value::Float(_)) => number_text(value)?,
                Value::Bool(_) => raw.get(i)?.0.clone(),
                Value::Null | Value::Seq(_) | Value::Map(_) => return None,
            };
            Some(item(i, text))
        })
        .collect()
}

/// The sequence at `p` read in place: each item's text, source map, start,
/// and whether it is a scalar.
fn raw_items(keys: &[YamlKey], source: &str, p: &[&str]) -> Vec<(String, Vec<usize>, usize, bool)> {
    let Some(i) = keys.iter().position(|k| k.path_is(p)) else {
        return Vec::new();
    };
    let key = &keys[i];
    let Some(colon) = key.tail(source).find(':') else {
        return Vec::new();
    };
    let from = key.key_start + colon + 1;
    let end = keys
        .get(i + 1)
        .filter(|next| next.key_start > from)
        .map_or(source.len(), |next| next.key_start);
    // Past a one-byte `:`, up to a key's start or the end: char boundaries.
    debug_assert!(source.is_char_boundary(from) && source.is_char_boundary(end));
    let Some(region) = source.get(from..end) else {
        return Vec::new();
    };
    let trimmed = region.trim_start_matches([' ', '\t']);
    if trimmed.starts_with('[') {
        flow_items(
            source,
            key.column,
            from + (region.len() - trimmed.len()) + 1,
            end,
        )
    } else {
        block_items(source, from, end)
    }
}

/// Whether `#` at `at` starts a comment: at a line start or after a blank.
fn comment_at(bytes: &[u8], at: usize) -> bool {
    bytes[at] == b'#' && (at == 0 || matches!(bytes[at - 1], b' ' | b'\t' | b'\n' | b'\r'))
}

/// Whether the byte at `at` starts a line break: a `\n` or a `\r` (a `\r\n`
/// starts at its `\r`).
fn is_break(bytes: &[u8], at: usize) -> bool {
    matches!(bytes[at], b'\n' | b'\r')
}

/// Past blanks, line breaks and comments.
fn skip_separation(bytes: &[u8], mut at: usize, end: usize) -> usize {
    while at < end {
        match bytes[at] {
            b' ' | b'\t' | b'\n' | b'\r' => at += 1,
            b'#' if comment_at(bytes, at) => {
                // To the line's end (or the region's).
                at += bytes[at..end]
                    .iter()
                    .position(|b| matches!(b, b'\n' | b'\r'))
                    .unwrap_or(end - at);
            }
            _ => break,
        }
    }
    at
}

/// The items of a flow sequence whose `[` ends before `at`.
fn flow_items(
    source: &str,
    column: usize,
    mut at: usize,
    end: usize,
) -> Vec<(String, Vec<usize>, usize, bool)> {
    // The region only: a read at `end` is out of bounds, never a byte past it.
    let bytes = source.as_bytes().get(..end).unwrap_or_default();
    let mut out = Vec::new();
    loop {
        at = skip_separation(bytes, at, end);
        if at >= end || bytes[at] == b']' {
            break;
        }
        let start = at;
        match bytes[at] {
            b'"' | b'\'' => {
                // A quoted item: the decoder unescapes it and finds its end.
                let Some(item) = scalar_at(source, at, column) else {
                    break;
                };
                at = item.end();
                let (text, map, _) = item.into_parts();
                out.push((text, map, start, true));
            }
            b'[' | b'{' => {
                // A nested collection: one item, not a scalar.
                let mut depth = 0usize;
                while at < end {
                    match bytes[at] {
                        b'[' | b'{' => depth += 1,
                        b']' | b'}' => {
                            depth -= 1;
                            if depth == 0 {
                                at += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    at += 1;
                }
                out.push((String::new(), Vec::new(), start, false));
            }
            _ => {
                // A plain item runs to `,`, `]` or a comment; its lines fold:
                // one line break is a space, each empty line a line break.
                let mut text = String::new();
                let mut map = Vec::new();
                let mut breaks: Vec<usize> = Vec::new();
                loop {
                    let line_start = at;
                    while at < end
                        && !matches!(bytes[at], b',' | b']')
                        && !is_break(bytes, at)
                        && !comment_at(bytes, at)
                    {
                        at += 1;
                    }
                    #[expect(
                        clippy::string_slice,
                        reason = "the scan stops only at ASCII bytes (blanks, `,`, `]`, `#`, \
                                  line breaks), past one, or at `end`: char boundaries"
                    )]
                    let line = &source[line_start..at];
                    let line = line.trim_end_matches([' ', '\t', '\r']);
                    if !line.is_empty() {
                        if !text.is_empty() {
                            match breaks.len() {
                                0 | 1 => {
                                    text.push(' ');
                                    map.push(breaks.first().copied().unwrap_or(line_start));
                                }
                                _ => {
                                    for b in &breaks[1..] {
                                        text.push('\n');
                                        map.push(*b);
                                    }
                                }
                            }
                        }
                        text.push_str(line);
                        map.extend(line_start..line_start + line.len());
                        breaks.clear();
                    }
                    if at >= end || !is_break(bytes, at) {
                        break;
                    }
                    // `\r\n` is one break, counted at its `\n`.
                    if bytes[at] == b'\r' && bytes.get(at + 1) == Some(&b'\n') {
                        at += 1;
                    }
                    breaks.push(at);
                    at += 1;
                    while at < end && matches!(bytes[at], b' ' | b'\t') {
                        at += 1;
                    }
                }
                out.push((text, map, start, true));
            }
        }
        at = skip_separation(bytes, at, end);
        if at < end && bytes[at] == b',' {
            at += 1;
        } else {
            break;
        }
    }
    out
}

/// The items of a block sequence in `from..end`: the lines whose `-` is at
/// the first item's column.
fn block_items(source: &str, from: usize, end: usize) -> Vec<(String, Vec<usize>, usize, bool)> {
    let mut out = Vec::new();
    let mut at = from;
    let mut item_column = None;
    // `raw_items` cuts `from..end` at char boundaries.
    debug_assert!(source.is_char_boundary(from) && source.is_char_boundary(end));
    let region = source.get(from..end).unwrap_or_default();
    let mut offset = 0;
    while offset < region.len() {
        let (_, next) = opentide_core::text::next_line(region, offset);
        let line = region.get(offset..next).unwrap_or_default();
        offset = next;
        let content = line.trim_start_matches([' ', '\t']);
        let dash = at + (line.len() - content.len());
        // A line break is one byte (the start of `\r\n`'s second is the line's
        // too), and no byte of a multi-byte character is one.
        let column = dash
            - source
                .bytes()
                .take(dash)
                .rposition(|byte| byte == b'\n' || byte == b'\r')
                .map_or(0, |n| n + 1);
        at += line.len();
        let rest = match content.strip_prefix('-') {
            Some(rest) if rest.is_empty() || rest.starts_with([' ', '\t', '\n', '\r']) => rest,
            _ => continue,
        };
        if *item_column.get_or_insert(column) != column {
            continue;
        }
        let lead = rest.len() - rest.trim_start_matches([' ', '\t']).len();
        let item_at = dash + 1 + lead;
        // The item as a YAML loader reads it: quoted, plain or a block
        // scalar, with its comment dropped.
        match scalar_at(source, item_at, column) {
            Some(s) => {
                let (text, map) = chomped_in_place(source, item_at, s);
                out.push((text, map, item_at, true));
            }
            None => out.push((String::new(), Vec::new(), item_at, false)),
        }
    }
    out
}

/// The source text of the escapes decoded by the quoted scalars that start
/// at `starts` (`\…` in double quotes, `''` in single quotes; a block or
/// plain scalar decodes none), sorted by start: what a span's end needs to
/// cover a whole escape.
pub(crate) fn escapes_of(source: &str, starts: impl Iterator<Item = usize>) -> Vec<ByteSpan> {
    let mut escapes: Vec<ByteSpan> = starts
        .filter(|&at| matches!(source.as_bytes().get(at), Some(b'"' | b'\'')))
        .filter_map(|at| scalar_at(source, at, 0))
        .flat_map(|scalar| scalar.into_parts().2)
        .collect();
    escapes.sort_by_key(|e| e.start);
    escapes.dedup();
    escapes
}

/// A body without its leading and trailing white space, with its map.
fn stripped(text: &str, map: &[usize]) -> (String, Vec<usize>) {
    let body = text.trim();
    let start = text.len() - text.trim_start().len();
    (body.to_string(), map_range(map, start, body.len()).to_vec())
}

/// The `len` entries of `map` from `offset`, or as many as it has there: a
/// decoder's map has an entry per byte of its text, so a short one is a
/// repair (counted), and the builder fills it up, never a panic.
fn map_range(map: &[usize], offset: usize, len: usize) -> &[usize] {
    match map.get(offset..offset.saturating_add(len)) {
        Some(range) => range,
        None => {
            note_repair();
            map.get(offset.min(map.len())..).unwrap_or_default()
        }
    }
}

/// A section header deploy writes itself, if a fragment has one: the byte
/// range of that line in the fragment's text.
fn section_header(text: &str) -> Option<(usize, usize, &str)> {
    // Comments and text strings are not sections: `/* rule of thumb */`.
    let masked = mask_comments_and_strings(text);
    let mut offset = 0;
    for line in masked.split('\n') {
        let trimmed = line.trim_start();
        let lead = line.len() - trimmed.len();
        let word: String = trimmed
            .chars()
            .take_while(|c| c.is_ascii_alphabetic())
            .collect();
        let rest = trimmed
            .trim_start_matches(|c: char| c.is_ascii_alphabetic())
            .trim_start();
        let header = match word.as_str() {
            "strings" | "condition" | "meta" if rest.starts_with(':') => Some(word.as_str()),
            "rule" if rest.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') => {
                Some("rule")
            }
            "private" | "global"
                if rest.starts_with("rule")
                    || rest.starts_with("private")
                    || rest.starts_with("global") =>
            {
                Some("rule")
            }
            _ => None,
        };
        if let Some(h) = header {
            let kind = match h {
                "strings" => "strings:",
                "condition" => "condition:",
                "meta" => "meta:",
                _ => "rule",
            };
            return Some((offset + lead, offset + line.trim_end().len(), kind));
        }
        offset += line.len() + 1;
    }
    None
}

/// `text` with its comments (`//`, `/* */`) and text strings (`"..."`)
/// blanked, byte for byte, newlines kept.
fn mask_comments_and_strings(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = bytes.to_vec();
    let mut i = 0;
    let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
        for b in &mut out[from..to] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    };
    while i < bytes.len() {
        match bytes[i] {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                let end = bytes[i..]
                    .iter()
                    .position(|b| *b == b'\n')
                    .map_or(bytes.len(), |n| i + n);
                blank(&mut out, i, end);
                i = end;
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let end = bytes[i + 2..]
                    .windows(2)
                    .position(|pair| pair == b"*/")
                    .map_or(bytes.len(), |n| i + 2 + n + 2);
                blank(&mut out, i, end);
                i = end;
            }
            b'"' => {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j] != b'"' && bytes[j] != b'\n' {
                    j += if bytes[j] == b'\\' { 2 } else { 1 };
                }
                let end = (j + 1).min(bytes.len());
                blank(&mut out, i, end);
                i = end;
            }
            _ => i += 1,
        }
    }
    // Only ASCII bytes were replaced, with ASCII: still UTF-8.
    String::from_utf8(out).unwrap_or_else(|_| text.to_string())
}

/// HarfangLab's decomposed `yara` block as the rule deploy assembles, or
/// `None` when it is not one (a `signature`, a header in a fragment, no
/// `strings` and `condition`).
pub(crate) fn decomposed_injection(source: &str, keys: &[YamlKey]) -> Option<InjectedQuery> {
    let block = ["configurations", "harfanglab", "yara"];
    let yara_key = find(keys, &block)?;
    if find(keys, &["configurations", "harfanglab", "yara", "signature"]).is_some() {
        return None;
    }
    let body = |name: &str| {
        let key = find(keys, &["configurations", "harfanglab", "yara", name])?;
        let s = scalar_at(source, key.scalar?, key.column)?;
        let (text, map, _) = s.into_parts();
        Some((text, map))
    };
    let doc = document(source);
    // `strings` is optional (harfanglab-1.0 1.14, #4222): absent or null, the rule has no
    // section, as deploy writes it. A value read otherwise than in place (an alias) is the
    // loader's text, mapped to where the value is written.
    let strings_p = ["configurations", "harfanglab", "yara", "strings"];
    let strings_value = doc
        .as_ref()
        .and_then(|doc| value_at(doc.node(), &strings_p))
        .map(|node| (node.value(), node.as_str().map(str::to_owned)));
    let strings = match strings_value {
        Some((Value::Null, _)) => None,
        Some((_, Some(text))) => body("strings").or_else(|| {
            let key = find(keys, &strings_p)?;
            let at = key.scalar.unwrap_or(key.key_start);
            Some((text.clone(), vec![at; text.len()]))
        }),
        _ => body("strings"),
    };
    let (condition, condition_map) = body("condition")?;
    if strings
        .as_ref()
        .is_some_and(|(text, _)| section_header(text).is_some())
        || section_header(&condition).is_some()
    {
        return None;
    }
    let yara_path = path(&block);
    let mut rule = Assembly {
        source,
        keys,
        doc,
        host: yara_key.key_start,
        b: Builder {
            core: parts::Builder::new(),
            items: Vec::new(),
        },
    };
    rule.imports();
    rule.rule_header();
    rule.meta_identity();
    rule.meta_lists();
    rule.meta_scoring();
    rule.bodies(
        strings.as_ref().map(|(text, map)| (text, map)),
        (&condition, &condition_map),
    );
    let Builder { core, items } = rule.b;
    // `inner` and `host_map`: one map entry per byte of the text
    // (`parts::Builder::into_parts`, proved).
    let (text, map, parts) = core.into_parts();
    // The assembled text covers the bodies' scalars and what lies between:
    // the block's own fields. The meta lines deploy writes from the object
    // (`id` is `metadata.uuid`) are not the query's place (B4: `validate
    // query` placed the rule at the UUID, line 4), unless nothing else is.
    let written = |own: bool| -> Vec<usize> {
        parts
            .iter()
            .filter(|p| !p.synthetic && (!own || p.field_path.starts_with(&yara_path)))
            .flat_map(|p| map[p.start..p.end].iter().copied())
            .collect()
    };
    let mut real = written(true);
    if real.is_empty() {
        real = written(false);
    }
    let start = real.iter().copied().min()?;
    let end = real.iter().copied().max()? + 1;
    let decoded = escapes_of(
        source,
        keys.iter()
            .filter_map(|k| k.scalar)
            .chain(items.iter().copied()),
    );
    Some(InjectedQuery {
        language: LanguageId::Yara,
        platform: "harfanglab".into(),
        field_path: yara_path,
        inner: text,
        host_map: map,
        escapes: decoded,
        host_span: ByteSpan::new(start, end),
        parts,
        style: ScalarStyle::Assembled,
        place: None,
    })
}

/// The path of a field of the block's `meta`.
fn meta_field(name: &str) -> Vec<String> {
    let mut p = path(&["configurations", "harfanglab", "yara", "meta"]);
    p.push(name.into());
    p
}

/// The rule being assembled from a decomposed HarfangLab `yara` block, and
/// what its text is read from.
struct Assembly<'a> {
    source: &'a str,
    keys: &'a [YamlKey],
    doc: Option<NodeRef>,
    /// The `yara` key's byte: where generated text points by default.
    host: usize,
    b: Builder,
}

impl Assembly<'_> {
    /// Where a piece of generated text points: the value of the field it
    /// stands for (its key, for a collection), else the `yara` key.
    fn host_of(&self, p: &[&str]) -> usize {
        find(self.keys, p).map_or(self.host, |k| k.scalar.unwrap_or(k.key_start))
    }

    /// The scalar at `p` as it reads in place, with its source map.
    fn in_place(&self, p: &[&str]) -> Option<(String, Vec<usize>)> {
        let key = find(self.keys, p)?;
        let at = key.scalar?;
        let scalar = scalar_at(self.source, at, key.column)?;
        Some(chomped_in_place(self.source, at, scalar))
    }

    /// `text`, what deploy writes for the value at `p`, with its source map:
    /// exact where the value reads in place, else every byte at its start.
    fn placed(&self, p: &[&str], text: String) -> (String, Vec<usize>) {
        match self.in_place(p) {
            Some(read) if read.0 == text => read,
            _ => {
                let map = vec![self.host_of(p); text.len()];
                (text, map)
            }
        }
    }

    /// The scalar at `p` as deploy reads it, as text ([`Json::to_text`]), with
    /// its source map ([`Self::placed`]). `None` when it is absent, `null`,
    /// empty or a collection.
    fn scalar(&self, p: &[&str]) -> Option<(String, Vec<usize>)> {
        let found = match &self.doc {
            Some(doc) => match value_at(doc.node(), p)? {
                node if matches!(node.value(), Value::Null | Value::Seq(_) | Value::Map(_)) => {
                    return None;
                }
                node => self.placed(p, Json::from_node(node).to_text()),
            },
            // Not valid YAML, which deploy cannot load: the value as it reads in place.
            None => self.in_place(p)?,
        };
        (!found.0.is_empty()).then_some(found)
    }

    /// The text of the string at `p` as deploy reads it: empty for a value
    /// that is no string.
    fn text(&self, p: &[&str]) -> String {
        match &self.doc {
            Some(doc) => value_at(doc.node(), p)
                .and_then(|node| node.as_str())
                .map(str::to_owned),
            None => deployed_text(self.source, self.keys, p),
        }
        .unwrap_or_default()
    }

    /// `text` escaped as deploy escapes every `meta` text (#4721), on the bytes
    /// the author wrote.
    fn push_escaped(&mut self, text: &str, map: &[usize], field: &[String]) {
        let (text, map) = escaped_in_place(text, map);
        self.b.push(&text, &map, field, false);
    }

    /// `key = "value"` with the value as the author wrote it, escaped.
    fn written(&mut self, key: &str, p: &[&str], value: Option<(String, Vec<usize>)>) {
        let field = path(p);
        let at = self.host_of(p);
        self.b.synthetic(&format!("        {key} = \""), at, &field);
        if let Some((text, map)) = value {
            self.push_escaped(&text, &map, &field);
        }
        self.b.synthetic("\"\n", at, &field);
    }

    /// `key = "value"` with the value escaped, as generated text.
    fn escaped(&mut self, key: &str, p: &[&str], value: &str) {
        let at = self.host_of(p);
        self.b.synthetic(
            &format!("        {key} = \"{}\"\n", escape(value)),
            at,
            &path(p),
        );
    }

    /// `key = "a<sep>b"`: the items as written, escaped and joined.
    fn joined(&mut self, key: &str, p: &[&str], values: &[Item], sep: &str) {
        let field = path(p);
        let at = self.host_of(p);
        self.b.synthetic(&format!("        {key} = \""), at, &field);
        for (i, item) in values.iter().enumerate() {
            self.b.items.push(item.start);
            if i > 0 {
                self.b.synthetic(sep, at, &field);
            }
            self.push_escaped(&item.text, &item.map, &item.path);
        }
        self.b.synthetic("\"\n", at, &field);
    }

    /// The items of the sequence at `p`.
    fn items(&self, p: &[&str]) -> Vec<Item> {
        items(
            self.keys,
            self.source,
            self.doc.as_ref().map(NodeRef::node),
            p,
        )
    }

    /// The `import` lines.
    fn imports(&mut self) {
        let imports = self.items(&["configurations", "harfanglab", "yara", "imports"]);
        if imports.is_empty() {
            return;
        }
        // The generated `import "…"` is the item's: a finding the engine
        // reports in it (an empty module name) lands on the item.
        for item in &imports {
            self.b.items.push(item.start);
            self.b.synthetic("import \"", item.start, &item.path);
            self.push_escaped(&item.text, &item.map, &item.path);
            self.b.synthetic("\"\n", item.start, &item.path);
        }
        let yara_path = path(&["configurations", "harfanglab", "yara"]);
        self.b.synthetic("\n", self.host, &yara_path);
    }

    /// `rule <name> {` and the `meta:` line.
    fn rule_header(&mut self) {
        let name = text_of(self.source, self.keys, &["name"]).unwrap_or_default();
        let mut rule_name = derived_rule_name(&name);
        if rule_name_problem(&name).is_some() {
            // `harfanglab_yara_rule_name` reports it; the bodies are still checked.
            rule_name = "opentide_rule".into();
        }
        let name_path = path(&["name"]);
        let at = self.host_of(&["name"]);
        self.b
            .synthetic(&format!("rule {rule_name} {{\n"), at, &name_path);
        // The meta lines deploy writes (`opentide-compile`'s `assembled`), in its order, every
        // text escaped as it escapes it. A field that is copied as it is (`id`, the dates,
        // `references`, `tags`, `context`, `os`, `arch`) keeps its map; the others are generated.
        let meta_path = path(&["configurations", "harfanglab", "yara", "meta"]);
        let at = self.host_of(&strs(&meta_path));
        self.b.synthetic("    meta:\n", at, &meta_path);
    }

    /// `id`, `title`, `description`, `author` and the dates.
    fn meta_identity(&mut self) {
        // Deploy writes a uuid in its canonical form.
        let uuid =
            self.scalar(&["metadata", "uuid"]).map(|read| {
                match opentide_core::ids::canonical(&read.0) {
                    Some(id) if id != read.0 => self.placed(&["metadata", "uuid"], id),
                    _ => read,
                }
            });
        self.written("id", &["metadata", "uuid"], uuid);
        let title = self.text(&["name"]);
        self.escaped("title", &["name"], &title);
        let description = self.text(&["description"]);
        self.escaped("description", &["description"], &description);
        let author = [
            vec!["metadata", "author"],
            vec!["metadata", "organisation", "name"],
        ]
        .into_iter()
        .map(|p| (self.text(&p), p))
        .find(|(text, _)| !text.is_empty())
        .unwrap_or_else(|| (String::new(), vec!["metadata", "author"]));
        self.escaped("author", &author.1, &author.0);
        for (key, field) in [("date", "created"), ("modified", "modified")] {
            let p = ["metadata", field];
            if let Some(value) = self.scalar(&p) {
                self.written(key, &p, Some(value));
            }
        }
    }

    /// The values of `references.public`, as deploy reads each: its text
    /// whole, the line break a block scalar ends in included.
    fn public_references(&self) -> Vec<Item> {
        let public = ["references", "public"];
        let item = |key: &str, value: Option<String>| {
            let p = [public[0], public[1], key];
            let (text, map) = match value {
                Some(text) => self.placed(&p, text),
                None => self.in_place(&p)?,
            };
            Some(Item {
                text,
                map,
                path: path(&p),
                start: self.host_of(&p),
            })
        };
        let Some(doc) = &self.doc else {
            // Not valid YAML, which deploy cannot load: the values as they read in place.
            return self
                .keys
                .iter()
                .filter(|k| k.path.len() == 3 && k.path[..2] == public)
                .filter_map(|k| item(&k.path[2], None))
                .collect();
        };
        let Some(Value::Map(entries)) = value_at(doc.node(), &public).map(|node| node.value())
        else {
            return Vec::new();
        };
        let text = |node: Node<'_>| Json::from_node(node).to_text();
        entries
            .iter()
            .filter_map(|entry| item(&text(entry.key), Some(text(entry.value))))
            .collect()
    }

    /// `references`, `tags`, `context`, `os`, `arch` and `classification`.
    fn meta_lists(&mut self) {
        // `references.public` values, joined with `\n` (the two characters).
        let refs = self.public_references();
        if !refs.is_empty() {
            self.joined("references", &["references", "public"], &refs, "\\n");
        }
        let tags = self.items(&["configurations", "harfanglab", "tags"]);
        if !tags.is_empty() {
            self.joined(
                "tags",
                &["configurations", "harfanglab", "tags"],
                &tags,
                ";",
            );
        }
        // `meta.os`: one system, or a list of them (harfanglab-1.0 1.14, #4222), each value
        // naming the systems it joins with commas (1.33, #4600).
        let os_path = meta_field("os");
        let os_items = self.items(&strs(&os_path));
        let os = self.scalar(&strs(&os_path));
        let os_names: Vec<&str> = if os_items.is_empty() {
            os_systems(os.iter().map(|(text, _)| text.as_str()))
        } else {
            os_systems(os_items.iter().map(|item| item.text.as_str()))
        };
        let file = file_context(&os_names);
        let context_path = meta_field("context");
        let contexts: Vec<Item> = self
            .items(&strs(&context_path))
            .into_iter()
            .map(|item| {
                // Deploy writes `file` as each system's file context, in order.
                if item.text == "file" && file != "file" {
                    Item {
                        text: file.clone(),
                        map: vec![item.start; file.len()],
                        ..item
                    }
                } else {
                    item
                }
            })
            .collect();
        if !contexts.is_empty() {
            self.joined("context", &strs(&context_path), &contexts, ",");
        }
        if os_items.is_empty() {
            self.written("os", &strs(&os_path), os);
        } else {
            self.joined("os", &strs(&os_path), &os_items, ",");
        }
        let arch_path = meta_field("arch");
        let arch_items = self.items(&strs(&arch_path));
        if !arch_items.is_empty() {
            self.joined("arch", &strs(&arch_path), &arch_items, ",");
        } else if let Some(arch) = self.scalar(&strs(&arch_path)) {
            self.written("arch", &strs(&arch_path), Some(arch));
        }
        let classification_path = meta_field("classification");
        let classification = self.text(&strs(&classification_path));
        if !classification.is_empty() {
            self.escaped(
                "classification",
                &strs(&classification_path),
                &classification,
            );
        }
    }

    /// `score` and `confidence`.
    fn meta_scoring(&mut self) {
        let (source, keys) = (self.source, self.keys);
        let score_path = meta_field("score");
        // A number is written as it is (harfanglab-1.0 1.14, #4222); a word by the table.
        let number = self
            .doc
            .as_ref()
            .and_then(|doc| value_at(doc.node(), &strs(&score_path)))
            .and_then(|node| match node.value() {
                Value::Int(number) => Some(number.to_string()),
                _ => None,
            });
        let score = self
            .scalar(&strs(&score_path))
            .and_then(|(s, _)| score_of(&s))
            .or_else(|| {
                let severity = text_of(source, keys, &["response", "alert_severity"])
                    .unwrap_or_else(|| "Informational".into());
                Some(score_of(&severity).unwrap_or("50"))
            })
            .unwrap_or("50");
        let at = self.host_of(&strs(&score_path));
        let score = number.as_deref().unwrap_or(score);
        self.b
            .synthetic(&format!("        score = {score}\n"), at, &score_path);
        let confidence_path = ["configurations", "harfanglab", "confidence"];
        let confidence = text_of(source, keys, &confidence_path).unwrap_or_default();
        let at = self.host_of(&confidence_path);
        self.b.synthetic(
            &format!("        confidence = \"{}\"\n", confidence_of(&confidence)),
            at,
            &path(&confidence_path),
        );
    }

    /// The `strings:` section when the block has `strings`, the `condition:`
    /// section, then the closing brace; each body is its text and source map.
    fn bodies(
        &mut self,
        strings: Option<(&String, &Vec<usize>)>,
        condition: (&String, &Vec<usize>),
    ) {
        let strings_p = ["configurations", "harfanglab", "yara", "strings"];
        let condition_p = ["configurations", "harfanglab", "yara", "condition"];
        let strings_path = path(&strings_p);
        let condition_path = path(&condition_p);
        let strings_at = self.host_of(&strings_p);
        let condition_at = self.host_of(&condition_p);
        if strings.is_some() {
            self.b
                .synthetic("    strings:\n", strings_at, &strings_path);
        } else {
            self.b
                .synthetic("    condition:\n", condition_at, &condition_path);
        }
        // `condition:` closes the strings: an unclosed hex string is found there.
        let sections = strings
            .map(|body| (body, (&strings_path, strings_at, Some("    condition:\n"))))
            .into_iter()
            .chain([(condition, (&condition_path, condition_at, None))]);
        for ((text, map), (field, at, header)) in sections {
            let (text, map) = stripped(text, map);
            let mut offset = 0;
            for line in text.split('\n') {
                self.b.synthetic("        ", at, field);
                self.b
                    .push(line, map_range(&map, offset, line.len()), field, false);
                self.b.synthetic("\n", at, field);
                offset += line.len() + 1;
            }
            if let Some(h) = header {
                self.b.synthetic(h, at, field);
            }
        }
        // The closing brace ends the condition: a condition cut short is found here.
        self.b.synthetic("}", condition_at, &condition_path);
    }
}

/// A finding of the YARA engine on an assembled rule, as the block reports
/// it, on the bytes the author wrote. A finding inside generated text (an
/// unclosed condition found at the closing brace) moves to the nearest byte
/// of the field it belongs to, or, when that field has none, onto its key.
/// No error is lost.
pub(crate) fn on_assembled(
    inj: &InjectedQuery,
    inner: &opentide_core::LineIndex,
    mut d: Diagnostic,
) -> Option<Diagnostic> {
    if inj.parts.is_empty() {
        return Some(d);
    }
    // `harfanglab_yara_import` (the model's, which `validate` and the editor
    // report) and the block's own checks report these.
    if matches!(
        d.code.as_str(),
        codes::YARA_UNKNOWN_MODULE | codes::YARA_EMPTY_SIGNATURE
    ) {
        return None;
    }
    let len = inj.inner.len();
    if len == 0 {
        return Some(d);
    }
    let start = inner.offset(d.range.start).min(len - 1);
    let end = inner.offset(d.range.end).max(start + 1).min(len);
    let (first, last) = match (start..end).find(|&i| !inj.is_synthetic(i)) {
        Some(first) => {
            let last = (first..end)
                .take_while(|&i| !inj.is_synthetic(i))
                .last()
                .unwrap_or(first);
            (first, last)
        }
        None => {
            let field = inj.part_at(start).map(|p| p.field_path.clone());
            // Text the field wrote, or one of its items (`tags.1` for `tags`).
            let same = |i: usize| {
                inj.part_at(i).is_some_and(|p| {
                    !p.synthetic && field.as_ref().is_some_and(|f| p.field_path.starts_with(f))
                })
            };
            let at = (0..start)
                .rev()
                .find(|&i| same(i))
                .or_else(|| (start..len).find(|&i| same(i)))
                // The field wrote nothing: the generated byte, which maps
                // onto the field's key.
                .unwrap_or(start);
            (at, at)
        }
    };
    d.range = opentide_core::Range::new(inner.position(first), inner.position(last + 1));
    Some(d)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A body's map shorter than its text (no decoder makes one) is cut where
    /// it ends, never sliced past it (#2617, #2652: `stripped` and `bodies`
    /// indexed `map[a..b]`), and the cut is a counted repair.
    #[test]
    fn a_short_map_is_cut_not_sliced_past() {
        let count = crate::tide::repair::thread_repairs;
        let before = count();
        assert_eq!(map_range(&[1, 2, 3], 1, 2), [2, 3]);
        assert_eq!(count(), before);
        assert_eq!(map_range(&[1, 2, 3], 2, 5), [3]);
        assert_eq!(map_range(&[1, 2, 3], 7, 1), [] as [usize; 0]);
        assert_eq!(map_range(&[1, 2, 3], usize::MAX, 2), [] as [usize; 0]);
        assert_eq!(count(), before + 3);
        let (body, map) = stripped("  ab  ", &[0, 1, 2]);
        assert_eq!((body.as_str(), map.as_slice()), ("ab", &[2][..]));
        assert_eq!(count(), before + 4);
        let (body, map) = stripped("  ab  ", &[0, 1, 2, 3, 4, 5]);
        assert_eq!((body.as_str(), map.as_slice()), ("ab", &[2, 3][..]));
        assert_eq!(count(), before + 4);
    }

    /// Each byte of an escape is at the character it writes, a character kept
    /// as it is keeps its bytes, and a dropped `\r` leaves none (#4721).
    #[test]
    fn an_escape_is_placed_at_its_character() {
        let text = "a\"é\r\n\u{1b}b";
        let map: Vec<usize> = (10..10 + text.len()).collect();
        let (out, places) = escaped_in_place(text, &map);
        assert_eq!(out, "a\\\"é\\n\\x1bb");
        assert_eq!(out, escape(text));
        assert_eq!(
            places,
            [10, 11, 11, 12, 13, 15, 15, 16, 16, 16, 16, 17],
            "a, the quote's two, é's two, the line break's two, the control's four, b"
        );
        // A map cut short stands at its last byte, never past it.
        let (out, places) = escaped_in_place("a\"", &[7]);
        assert_eq!((out.as_str(), places), ("a\\\"", vec![7, 7, 7]));
        assert_eq!(escaped_in_place("", &[]), (String::new(), Vec::new()));
    }

    #[test]
    fn a_comment_runs_to_the_end_of_the_region() {
        // No line break after the comment: it ends where the region does,
        // which is before the source's end.
        assert_eq!(skip_separation(b"a # c", 1, 5), 5);
        assert_eq!(skip_separation(b"a # c\nb", 1, 5), 5);
        assert_eq!(skip_separation(b"a # c\nb", 1, 7), 6);
        assert_eq!(skip_separation(b"a #c\r\n b", 1, 8), 7);
    }

    #[test]
    fn a_plain_flow_item_stops_at_the_end_of_its_region() {
        // `end` cuts the text inside the item: the byte at `end` is not read.
        let source = "[ab cd]";
        let items = flow_items(source, 0, 1, 3);
        assert_eq!(items, [("ab".to_owned(), vec![1, 2], 1, true)]);
        let items = flow_items(source, 0, 1, 2);
        assert_eq!(items, [("a".to_owned(), vec![1], 1, true)]);
    }

    #[test]
    fn a_plain_flow_item_folds_its_lines() {
        let item = |text: &str, map: Vec<usize>| [(text.to_owned(), map, 1, true)];
        // One break is a space, at the break's byte; the next line's blanks go.
        assert_eq!(flow_items("[a\n  b]", 0, 1, 7), item("a b", vec![1, 2, 5]));
        // Each empty line is a line break.
        assert_eq!(
            flow_items("[a\n\n\nb]", 0, 1, 7),
            item("a\n\nb", vec![1, 3, 4, 5])
        );
        // The item ends at a `,`, a `]` or a comment that starts a line.
        assert_eq!(flow_items("[a\n, b]", 0, 1, 7).len(), 2);
        assert_eq!(flow_items("[a\n# c\n b]", 0, 1, 10), item("a", vec![1]));
    }

    #[test]
    fn a_flow_sequence_ends_at_its_closing_bracket() {
        assert_eq!(flow_items("[]", 0, 1, 2), []);
        assert_eq!(
            flow_items("[a,]", 0, 1, 4),
            [("a".to_owned(), vec![1], 1, true)]
        );
        assert_eq!(
            flow_items("[a, ]x", 0, 1, 6),
            [("a".to_owned(), vec![1], 1, true)]
        );
    }

    #[test]
    fn a_nested_item_and_blanks_after_a_break_stop_at_the_end_of_the_region() {
        let items = flow_items("[[ab]]", 0, 1, 3);
        assert_eq!(items, [(String::new(), Vec::new(), 1, false)]);
        let items = flow_items("[a\n  ]", 0, 1, 5);
        assert_eq!(items, [("a".to_owned(), vec![1], 1, true)]);
    }

    #[test]
    fn rule_names_follow_deploy() {
        assert_eq!(derived_rule_name("Cmd String-Exec"), "cmd_string_exec");
        assert_eq!(derived_rule_name("2024 Loader"), "rule_2024_loader");
        assert_eq!(derived_rule_name("a/b"), "a_b");
        assert_eq!(derived_rule_name("Détection"), "détection");
        assert!(rule_name_problem("Détection").is_some());
        assert!(rule_name_problem("Condition").is_some());
        assert!(rule_name_problem("Cmd String").is_none());
        assert!(rule_name_problem(&"a".repeat(128)).is_none());
        assert!(rule_name_problem(&"a".repeat(129)).is_some());
    }

    /// The assembled rule escapes a `meta` value as the compiler does: no
    /// raw tab or control character (#1939).
    #[test]
    fn meta_values_escape_control_characters() {
        assert_eq!(escape("é\t😀\u{1b}\r\n"), "é\\t😀\\x1b\\n");
    }

    /// The model's YARA lists (0.28.1's, copied so `opentide-schema` needs no
    /// YARA engine) are the language catalog's.
    #[test]
    fn the_model_knows_the_catalog_s_modules_and_keywords() {
        use opentide_schema::objects::platform::harfanglab::yara::{YARA_KEYWORDS, YARA_MODULES};
        use opentide_yara::catalog::Catalog;
        let catalog = Catalog::cached();
        let modules: std::collections::BTreeSet<String> =
            YARA_MODULES.iter().map(|m| (*m).to_owned()).collect();
        assert_eq!(modules, catalog.known_modules);
        let keywords: std::collections::BTreeSet<String> =
            YARA_KEYWORDS.iter().map(|k| (*k).to_owned()).collect();
        let missing: Vec<&String> = keywords.difference(&catalog.keywords).collect();
        assert!(
            missing.is_empty(),
            "keywords the catalog lacks: {missing:?}"
        );
    }

    /// The model's HarfangLab scan contexts (copied, as the modules are) are the
    /// HarfangLab profile's `context_values` (#4211).
    #[test]
    fn the_model_knows_the_catalog_s_harfanglab_contexts() {
        use opentide_schema::objects::platform::harfanglab::yara::HARFANGLAB_CONTEXTS;
        use opentide_yara::catalog::Catalog;
        let model: std::collections::BTreeSet<&str> = HARFANGLAB_CONTEXTS.iter().copied().collect();
        let catalog: std::collections::BTreeSet<&str> = Catalog::cached().profiles["harfanglab"]
            .context_values
            .iter()
            .map(String::as_str)
            .collect();
        assert_eq!(model, catalog);
        assert_eq!(model.len(), HARFANGLAB_CONTEXTS.len());
    }

    #[test]
    fn section_headers() {
        assert!(section_header("$a = \"x\"\ncondition:\n  $a").is_some());
        assert!(section_header("rule x {").is_some());
        assert!(section_header("$a = \"rule x\"").is_none());
        assert!(section_header("$a and pe.is_dll()").is_none());
        // Comments and text strings hold no header.
        assert!(section_header("/* rule of thumb */\n$a").is_none());
        assert!(section_header("$a // condition: below\nand $b").is_none());
        assert!(section_header("/*\nrule x {\n*/ $a").is_none());
        assert!(section_header("$a = \"x\" /* c */\ncondition:\n  $a").is_some());
    }

    /// #1946: keep chomping (`|+`) looked for the line break after the
    /// text's last byte, inside a multi-byte character when the text ends
    /// with one, and panicked.
    #[test]
    fn chomping_after_multi_byte_text_keeps_its_line_breaks() {
        for (header, want) in [
            ("|+", "café é😀\n\n\n"),
            ("|", "café é😀\n"),
            ("|-", "café é😀"),
            ("|+ # é😀", "café é😀\n\n\n"),
        ] {
            let source = format!("description: {header}\n  café é😀\n\n\nname: é\n");
            let keys = crate::tide::yaml_scalar::mapping_keys(&source);
            assert_eq!(
                deployed_text(&source, &keys, &["description"]).as_deref(),
                Some(want),
                "{header}"
            );
            assert_eq!(
                deployed_text(&source, &keys, &["name"]).as_deref(),
                Some("é")
            );
        }
    }

    /// #1946: list items, section headers and masks among multi-byte text.
    #[test]
    fn items_headers_and_masks_among_multi_byte_text() {
        let source = "tags:\n  - é😀 # é\n  - 'é''😀'\nnames: [é😀 , \"é\\u00e9\", [é] ,\n  é\n\n  😀 # é\n]\n";
        let keys = crate::tide::yaml_scalar::mapping_keys(source);
        let texts = |p: &[&str]| -> Vec<String> {
            raw_items(&keys, source, p)
                .into_iter()
                .map(|item| item.0)
                .collect()
        };
        assert_eq!(texts(&["tags"]), ["é😀", "é'😀"]);
        assert_eq!(texts(&["names"]), ["é😀", "éé", "", "é\n😀"]);
        assert_eq!(
            stripped(" é😀 \n", &[0, 1, 2, 3, 4, 5, 6, 7, 8]),
            ("é😀".into(), (1..7).collect())
        );
        assert_eq!(stripped(" \n", &[0, 1]), (String::new(), Vec::new()));
        assert!(section_header("// é😀\ncondition: é").is_some());
        assert!(section_header("conditioné: x").is_none());
        assert_eq!(
            mask_comments_and_strings("é /* 😀 */ é // é\né"),
            format!("é{}é{}\né", " ".repeat(12), " ".repeat(6))
        );
    }

    /// #3378: keep chomping, flow lists (their lines fold, a comment ends at
    /// the line's end) and block lists read a lone `\r` and `\r\n` as line
    /// breaks: the same texts, and the mapped bytes on the same lines.
    #[test]
    fn lists_and_chomping_read_lines_ending_in_cr() {
        let lf = "tags:\n  - a # n\n  -   b\n    c\n  - 'd'\nnames: [x\n  y\n\n  z ,\n  w # n\n]\ndescription: |+\n  t\n\n\nname: n\n";
        // The line (as LSP 3.17 counts) the byte `at` is on.
        let line_of = |text: &str, at: usize| {
            let (mut line, mut from) = (0, 0);
            loop {
                let (_, next) = opentide_core::text::next_line(text, from);
                if at < next || next >= text.len() {
                    return line;
                }
                (line, from) = (line + 1, next);
            }
        };
        let read = |text: &str| {
            let keys = crate::tide::yaml_scalar::mapping_keys(text);
            let mut out = Vec::new();
            for p in [["tags"], ["names"]] {
                for (item, map, _, _) in raw_items(&keys, text, &p) {
                    let lines: Vec<usize> = map.iter().map(|at| line_of(text, *at)).collect();
                    out.push((item, lines));
                }
            }
            let kept = deployed_text(text, &keys, &["description"]);
            (out, kept)
        };
        let want = read(lf);
        assert_eq!(want.0.len(), 5, "{want:?}");
        assert_eq!(want.1.as_deref(), Some("t\n\n\n"));
        for break_ in ["\r\n", "\r"] {
            let got = read(&lf.replace('\n', break_));
            assert_eq!(got.1, want.1, "{break_:?}");
            assert_eq!(got.0.len(), want.0.len(), "{break_:?}");
            for (g, w) in got.0.iter().zip(&want.0) {
                assert_eq!(g.0, w.0, "{break_:?}");
                assert_eq!(g.1, w.1, "{break_:?} {}", g.0);
            }
        }
    }

    /// #3378: a comment in a flow list ends at a lone `\r` or `\r\n` as at
    /// `\n`; a `#` that follows no blank is no comment.
    #[test]
    fn flow_list_comments_end_at_any_line_break() {
        let items = |text: &str| -> Vec<String> {
            let keys = crate::tide::yaml_scalar::mapping_keys(text);
            raw_items(&keys, text, &["names"])
                .into_iter()
                .map(|item| item.0)
                .collect()
        };
        for lf in [
            "names: [a, # c1\n  b, # c2\n  c\n]\n",
            "names: [a, # c1\n  # c2\n  b ]\nr: 1\n",
            "names: [a,#b]\nr: 1\n",
            "names: [a\n  , b # c\n]\n",
        ] {
            let want = items(lf);
            assert!(want.len() >= 2, "{lf:?} {want:?}");
            for break_ in ["\r\n", "\r"] {
                assert_eq!(items(&lf.replace('\n', break_)), want, "{lf:?} {break_:?}");
            }
        }
        assert_eq!(
            items("names: [a, # c1\r  b, # c2\r  c\r]\r"),
            ["a", "b", "c"]
        );
        assert_eq!(items("names: [a,#b]\r"), ["a", "#b"]);
    }
}
