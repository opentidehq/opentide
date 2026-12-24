//! YARA in Tide objects (yara-1.0; harfanglab-1.0 1.2, bitdefender-1.0).
//!
//! Two shapes reach the YARA engine:
//!
//! - **`signature`**: `configurations.{harfanglab,bitdefender}.yara.signature`,
//!   a whole YARA text, analysed as it is written under the platform's profile
//!   (an ordinary one-scalar injection, [`crate::tide::injection`]). Deploy
//!   sends the same text with `\n` line endings and a final line break; the
//!   analysed text stays the author's, whose bytes every position is in;
//! - **the decomposed HarfangLab form**: the one rule HarfangLab's deploy
//!   builds from `yara.imports`, `yara.strings`, `yara.condition`, `yara.meta`
//!   and the rule's own fields. Its text is deploy's, built by the one builder
//!   ([`document::yara`]), and each run of it is mapped here to the field it
//!   comes from: a body keeps a map to its own scalar, so a finding lands
//!   where it is written; the text deploy generates is marked synthetic.
//!
//! The block's constraint codes (`harfanglab_rule_kind`, `_yara_form`,
//! `_yara_section_header`, `_yara_import`, `_yara_rule_name`) are the
//! model's (`opentide_schema::objects::platform::harfanglab::yara`), which
//! `opentide validate` and the editor report on the block; the engine's
//! finding for the same fault gives way ([`on_assembled`]).
//!
//! What a YAML loader gives deploy is read with the workspace's one YAML
//! reader ([`crate::tide::yaml`]).

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use crate::tide::parts;
use crate::tide::yaml_keys::YamlKey;
use crate::tide::yaml_scalar::scalar_at;
use crate::tide::{InjectedQuery, ScalarStyle};
use opentide_core::platform::PlatformId;
use opentide_core::tree::{self, Node, NodeRef, Value};
use opentide_core::{ByteSpan, Diagnostic, LanguageId, codes};
use opentide_schema::objects::platform::harfanglab::document::{
    self, At, FieldText, Form, Origin, Sink,
};

pub(crate) fn path(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|p| p.to_string()).collect()
}

pub(crate) fn find<'a>(keys: &'a [YamlKey], p: &[&str]) -> Option<&'a YamlKey> {
    keys.iter().find(|k| k.path_is(p))
}

/// The value at `p` in `doc`; a list index is a path component too.
pub(crate) fn value_at<'a>(doc: Node<'a>, p: &[&str]) -> Option<Node<'a>> {
    p.iter().try_fold(doc, |v, k| match v.value() {
        Value::Seq(items) => items.get(k.parse::<usize>().ok()?),
        Value::Map(_) => v.get(k),
        _ => None,
    })
}

/// An item read in place: its text, source map, start, and whether it is a scalar.
type RawItem = (String, Vec<usize>, usize, bool);

/// The sequence at `p` of a file that does not load, read in place.
fn raw_items(keys: &[YamlKey], source: &str, p: &[&str]) -> Vec<RawItem> {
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
                let (text, map) = s.into_deployed();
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

/// The fields of the rule a file that does not load can be read for.
const UNLOADED: [&[&str]; 11] = [
    &["name"],
    &["description"],
    &["metadata", "uuid"],
    &["metadata", "author"],
    &["metadata", "organisation", "name"],
    &["metadata", "created"],
    &["metadata", "modified"],
    &["response", "alert_severity"],
    &["configurations", "harfanglab", "confidence"],
    &["configurations", "harfanglab", "yara", "strings"],
    &["configurations", "harfanglab", "yara", "condition"],
];

/// The other fields of the `meta` block read so.
const UNLOADED_META: [&str; 4] = ["os", "arch", "classification", "score"];

/// The lists read so, item by item.
const UNLOADED_LISTS: [&[&str]; 5] = [
    &["configurations", "harfanglab", "tags"],
    &["configurations", "harfanglab", "yara", "imports"],
    &["configurations", "harfanglab", "yara", "meta", "context"],
    &["configurations", "harfanglab", "yara", "meta", "os"],
    &["configurations", "harfanglab", "yara", "meta", "arch"],
];

/// A rule read line by line from a file that does not load.
#[derive(Default)]
struct Draft {
    text: Option<String>,
    /// The items of a list, `None` for one that is no scalar.
    items: Option<Vec<Option<String>>>,
    fields: Vec<(String, Draft)>,
}

impl Draft {
    fn at(&mut self, path: &[String]) -> &mut Self {
        let Some((step, rest)) = path.split_first() else {
            return self;
        };
        let index = self
            .fields
            .iter()
            .position(|(key, _)| key == step)
            .unwrap_or_else(|| {
                self.fields.push((step.clone(), Self::default()));
                self.fields.len() - 1
            });
        self.fields[index].1.at(rest)
    }

    fn write(&self, builder: &mut tree::Builder) {
        if let Some(items) = &self.items {
            builder.seq();
            for item in items {
                builder.scalar(match item {
                    Some(text) => tree::Scalar::Str(text),
                    None => tree::Scalar::Null,
                });
            }
            builder.end();
        } else if let Some(text) = &self.text {
            builder.scalar(tree::Scalar::Str(text));
        } else {
            builder.map();
            for (key, field) in &self.fields {
                builder.scalar(tree::Scalar::Str(key));
                field.write(builder);
            }
            builder.end();
        }
    }
}

/// Where the text of a field of the rule is written.
struct Places<'a> {
    source: &'a str,
    /// Each key by its path, the first of it.
    index: HashMap<&'a [String], &'a YamlKey>,
    keys: &'a [YamlKey],
    /// The items of the lists of a file that does not load, which has no keys for them: each
    /// with its read text and map, and where it starts.
    items: BTreeMap<Vec<String>, RawItem>,
}

impl<'a> Places<'a> {
    fn key(&self, p: &[String]) -> Option<&'a YamlKey> {
        self.index.get(p).copied()
    }

    /// Where `p` is written: its value, or its key.
    fn host(&self, p: &[String]) -> Option<usize> {
        self.items
            .get(p)
            .map(|item| item.2)
            .or_else(|| self.key(p).map(|k| k.scalar.unwrap_or(k.key_start)))
    }

    /// The value at `p` as a YAML loader gives it to deploy, read in place.
    fn read(&self, p: &[String]) -> Option<(String, Vec<usize>)> {
        match self.items.get(p) {
            Some(item) => Some((item.0.clone(), item.1.clone())),
            None => self.key(p)?.deployed(self.source),
        }
    }

    /// The rule of a file that does not load, as far as its lines read; its list items are
    /// held for their places.
    fn unloaded(&mut self) -> Option<NodeRef> {
        let mut draft = Draft::default();
        let meta = |name: &str| path(&["configurations", "harfanglab", "yara", "meta", name]);
        let references = self
            .keys
            .iter()
            .filter(|k| k.path.len() == 3 && k.path[..2] == ["references", "public"])
            .map(|k| k.path.clone());
        let fields: Vec<Vec<String>> = UNLOADED
            .iter()
            .map(|p| path(p))
            .chain(UNLOADED_META.iter().map(|name| meta(name)))
            .chain(references)
            .collect();
        for p in fields {
            if let Some((text, _)) = self.read(&p) {
                draft.at(&p).text = Some(text);
            }
        }
        for p in UNLOADED_LISTS {
            let raw = raw_items(self.keys, self.source, p);
            if raw.is_empty() {
                continue;
            }
            let p = path(p);
            let field = draft.at(&p);
            field.text = None;
            field.items = Some(
                raw.iter()
                    .map(|item| item.3.then(|| item.0.clone()))
                    .collect(),
            );
            for (index, item) in raw.into_iter().enumerate() {
                let mut at = p.clone();
                at.push(index.to_string());
                self.items.insert(at, item);
            }
        }
        let mut builder = tree::Builder::new();
        draft.write(&mut builder);
        builder.finish().ok()
    }
}

/// Each key by its path, the first of a path written twice.
pub(crate) fn by_path(keys: &[YamlKey]) -> HashMap<&[String], &YamlKey> {
    let mut index = HashMap::with_capacity(keys.len());
    for key in keys {
        index.entry(key.path.as_slice()).or_insert(key);
    }
    index
}

/// Whether `field` is text deploy takes into a rule's `meta` or header from elsewhere than
/// the YARA block's own bodies and lists: it has no token and no cursor there.
fn is_generated_field(field: &[String]) -> bool {
    let names: Vec<&str> = field.iter().map(String::as_str).collect();
    matches!(
        names.as_slice(),
        ["name" | "description"]
            | ["metadata", "author"]
            | ["metadata", "organisation", "name"]
            | ["configurations", "harfanglab", "confidence"]
            | [
                "configurations",
                "harfanglab",
                "yara",
                "meta",
                "classification" | "score"
            ]
    )
}

/// The source map of the document, as the builder writes it.
struct Mapping<'a> {
    places: Places<'a>,
    /// The `yara` key's byte: where text no field holds points.
    host: usize,
    /// The assembled text and its map (`parts::Builder`, proved).
    b: parts::Builder,
    maps: HashMap<Vec<String>, Rc<[usize]>>,
}

impl Mapping<'_> {
    fn synthetic(&mut self, text: &str, host: usize, field: &[String]) {
        self.b = std::mem::take(&mut self.b).synthetic(text, host, field);
    }

    fn push(&mut self, text: &str, map: &[usize], field: &[String], synthetic: bool) {
        self.b = std::mem::take(&mut self.b).push(text, map, field, synthetic);
    }

    fn host_of(&self, field: &[String]) -> usize {
        self.places.host(field).unwrap_or(self.host)
    }

    /// The source byte of each byte of what deploy writes for a field: exact where the value
    /// reads in place as that text, else every byte at its start.
    fn map(&mut self, value: FieldText<'_>) -> Rc<[usize]> {
        // A field has one text in a rule, so its map is worked out once.
        if let Some(map) = self.maps.get(value.field)
            && map.len() == value.text.len()
        {
            return Rc::clone(map);
        }
        let own = value.form == Form::Own && !is_generated_field(value.field);
        let read = own
            .then(|| self.places.read(value.field))
            .flatten()
            .filter(|(text, map)| text == value.text && map.len() == text.len());
        let map: Rc<[usize]> = match read {
            Some((_, map)) => map.into(),
            None => vec![self.host_of(value.field); value.text.len()].into(),
        };
        self.maps.insert(value.field.to_vec(), Rc::clone(&map));
        map
    }
}

impl Sink for Mapping<'_> {
    fn run(&mut self, text: &str, origin: Origin<'_>) {
        match origin {
            Origin::Generated { field, at } => {
                let at = match at {
                    At::Field(p) => p,
                    At::Byte(value, _) => value.field,
                };
                let host = self.host_of(at);
                self.synthetic(text, host, field);
            }
            Origin::Copied { value, from } => {
                let map = self.map(value);
                let map = map.get(from..from + text.len()).unwrap_or_default();
                let synthetic = is_generated_field(value.field);
                self.push(text, map, value.field, synthetic);
            }
            Origin::Escape { value, at } => {
                let host = self.map(value).get(at).copied().unwrap_or(self.host);
                let synthetic = is_generated_field(value.field);
                self.push(text, &vec![host; text.len()], value.field, synthetic);
            }
        }
    }
}

/// HarfangLab's decomposed `yara` block as the rule deploy assembles, or `None` when it is
/// not one: a `signature`, no `yara` mapping, or a section header in a body (which the model
/// reports). `source` loads as `root`, `None` when it does not load; deploy cannot load such a
/// file, and it is analysed as far as its lines read once it has a `condition`.
pub(crate) fn decomposed_injection(
    source: &str,
    keys: &[YamlKey],
    root: Option<Node<'_>>,
) -> Option<InjectedQuery> {
    let block = ["configurations", "harfanglab", "yara"];
    let yara_key = find(keys, &block)?;
    let mut places = Places {
        source,
        index: by_path(keys),
        keys,
        items: BTreeMap::new(),
    };
    let unloaded;
    let root = match root {
        Some(root) => {
            let yara = value_at(root, &block)?;
            let Value::Map(_) = yara.value() else {
                return None;
            };
            // A `signature` of `null` is none: deploy assembles the rule.
            if yara
                .get("signature")
                .is_some_and(|signature| !matches!(signature.value(), Value::Null))
            {
                return None;
            }
            root
        }
        None => {
            if find(keys, &["configurations", "harfanglab", "yara", "signature"]).is_some() {
                return None;
            }
            find(keys, &["configurations", "harfanglab", "yara", "condition"])?.read(source)?;
            unloaded = places.unloaded()?;
            unloaded.node()
        }
    };
    let header = |name: &str| {
        value_at(root, &["configurations", "harfanglab", "yara", name])
            .and_then(Node::as_str)
            .is_some_and(|text| section_header(text).is_some())
    };
    if header("strings") || header("condition") {
        return None;
    }
    let mut rule = Mapping {
        places,
        host: yara_key.key_start,
        b: parts::Builder::new(),
        maps: HashMap::new(),
    };
    document::yara::write(root, &mut rule);
    let Mapping {
        places, b: built, ..
    } = rule;
    let yara_path = path(&block);
    // `inner` and `host_map`: one map entry per byte of the text
    // (`parts::Builder::into_parts`, proved).
    let (text, map, parts) = built.into_parts();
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
    // A rule of which the file writes nothing stands on the block's key.
    let start = real.iter().copied().min().unwrap_or(yara_key.key_start);
    let end = real
        .iter()
        .copied()
        .max()
        .map_or(yara_key.key_start + "yara".len(), |at| at + 1);
    let decoded = escapes_of(
        source,
        keys.iter()
            .filter_map(|k| k.scalar)
            .chain(places.items.values().map(|item| item.2)),
    );
    Some(InjectedQuery {
        language: LanguageId::Yara,
        platform: PlatformId::Harfanglab,
        field_path: yara_path,
        inner: text.into(),
        host_map: map.into(),
        escapes: decoded.into(),
        host_span: ByteSpan::new(start, end),
        parts,
        style: ScalarStyle::Assembled,
        place: None,
    })
}

/// Whether the block has no `condition`, which the model reports
/// (`harfanglab_rule_shape`'s decomposed form): the engine's finding on the empty section
/// deploy would write is that fault again.
fn without_condition(configurations: Option<Node<'_>>, field: &[String]) -> bool {
    matches!(field, [.., yara, condition] if yara == "yara" && condition == "condition")
        && configurations
            .and_then(|c| value_at(c, &["harfanglab", "yara", "condition"]))
            .is_none_or(|node| matches!(node.value(), Value::Null))
}

/// A finding of the YARA engine on an assembled rule, as the block reports
/// it, on the bytes the author wrote. A finding inside generated text (an
/// unclosed condition found at the closing brace) moves to the nearest byte
/// of the field it belongs to, or, when that field has none, onto its key.
/// No error is lost: the one the model reports for a missing `condition` gives way.
pub(crate) fn on_assembled(
    inj: &InjectedQuery,
    inner: &opentide_core::LineIndex,
    configurations: Option<Node<'_>>,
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
            if field
                .as_ref()
                .is_some_and(|field| without_condition(configurations, field))
            {
                return None;
            }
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

    /// A scalar's value as a YAML loader gives it to deploy.
    fn deployed_text(source: &str, keys: &[YamlKey], p: &[&str]) -> Option<String> {
        find(keys, p)?.deployed(source).map(|(text, _)| text)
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
            let keys = crate::tide::yaml_keys::mapping_keys(&source);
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
        let keys = crate::tide::yaml_scalar::line_keys(source);
        let texts = |p: &[&str]| -> Vec<String> {
            raw_items(&keys, source, p)
                .into_iter()
                .map(|item| item.0)
                .collect()
        };
        assert_eq!(texts(&["tags"]), ["é😀", "é'😀"]);
        assert_eq!(texts(&["names"]), ["é😀", "éé", "", "é\n😀"]);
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
            let keys = crate::tide::yaml_scalar::line_keys(text);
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
            let keys = crate::tide::yaml_scalar::line_keys(text);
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
