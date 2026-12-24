//! The YAML node tree: the one YAML reader of the workspace. opentide-schema
//! converts a model from it (UC-1.2, #808, re-exported as
//! `opentide_schema::node`), and opentide-analysis reads Tide objects with it
//! (#850). It lives here, at the bottom layer, so that every engine crate,
//! published or not, reads YAML the same way.
//!
//! The text is read as **YAML 1.2** with the core schema, by the saphyr
//! project's crates: [`saphyr_parser`] turns the text into events, each with
//! its span, and what a scalar says is read between its marks by [`scalar`], the
//! one reader of the workspace (#4757). This module resolves each plain scalar by the core schema (`true`,
//! `null`, `0x1f`, `.inf`, `1.5`; everything else is a string), with a
//! classifier proved against its grammar, assembles the events into a tree
//! that keeps every node's position, and refuses what an object file must not
//! hold:
//!
//! - a key written twice in one mapping (the YAML specification requires
//!   unique keys; equal means the same resolved scalar, so `true` and `True`
//!   collide and `1` and `"1"` do not);
//! - a key that is not a scalar (`? [a, b] : c`);
//! - a tag other than the core schema's (`!!str`, `!!int`, `!!float`,
//!   `!!bool`, `!!null`, `!!seq`, `!!map`) or the non-specific `!`, and a
//!   scalar its core tag does not fit (`!!int abc`);
//! - an alias to its own, unfinished, anchor (a recursive alias);
//! - more than one document;
//! - nesting deeper than [`MAX_DEPTH`];
//! - aliases that expand past [`MAX_EXPANDED_NODES`] (a "billion laughs").
//!
//! The tree is an arena per document ([`crate::tree`], ADR 0019): one record per node,
//! the children of every collection and one text buffer. An alias shares its anchor's
//! node, so a tree of aliases costs one node per anchor however many times it is used. A reader that copies the
//! tree out (JSON, a model, a host-language value) copies every alias in full, so
//! the loader bounds that copy (#1927).
//!
//! What this reads differently from PyYAML's YAML 1.1 loader (the one
//! opentide 0.23.0 read rules with) is the table in `crates/opentide-schema/YAML.md`, generated and
//! checked by opentide-schema's `tests/yaml_table.rs` from its
//! `tests/oracle/yaml_cases.toml`.
//!
//! Positions are the CLI's: lines and columns from 1, columns in Unicode code
//! points. [`Document::span`] and [`Document::yaml_line`] place a field path.

mod accounts;
mod locate;

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::Arc;

use saphyr::{Scalar, ScalarStyle, Tag};
use saphyr_parser::{Event, Parser, ScanError};
use vstd::prelude::*;

use crate::tree::{KeyRef, NodeRef, Scalar as TreeScalar, Tree, Writer};
use accounts::Accounts;
use scalar::Form;

/// A `String` that keeps up to 24 bytes inline ([`compact_str`]): what a mapping key is
/// compared by while a document is read.
pub use compact_str::CompactString;
pub(crate) use locate::{LineCell, split_lines};
pub use locate::{Locator, Span};

/// How deeply collections may nest. A Tide object nests a dozen levels; the
/// bound keeps every walk over a tree (comparison, cloning, writing) far from
/// the stack's limit.
#[verus_verify]
pub const MAX_DEPTH: usize = 512;

/// How many nodes a document may hold once every alias is expanded, unless
/// [`EXPANSION_FACTOR`] times the nodes written is more. A Tide object holds
/// a few hundred; nested aliases that repeat each other ten times reach this
/// at five levels, where copying the tree out takes about half a second
/// and each further level ten times longer (#1927).
#[verus_verify]
pub const MAX_EXPANDED_NODES: u64 = 100_000;

/// How many times its written size a document past [`MAX_EXPANDED_NODES`]
/// may expand to, so a large file without nested aliases still loads.
#[verus_verify]
pub const EXPANSION_FACTOR: u64 = 10;

pub use mark::Mark;
use mark::Marks;

/// [`Mark`], in a module of its own: its fields are private to the rest of
/// `node` too.
mod mark;

/// Why a document could not be read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoadErrorKind {
    /// The bytes are not UTF-8.
    NotUtf8,
    /// The text is not YAML (the parser's error).
    Syntax,
    /// A tab where the indentation belongs: YAML indents with spaces. The
    /// scanner has three messages that say so; the loader maps them all here.
    TabIndentation,
    /// A mapping repeats a key.
    DuplicateKey,
    /// A mapping key is a sequence or a mapping.
    ComplexKey,
    /// A tag outside the core schema, or a scalar its core tag does not fit.
    Tag,
    /// An alias inside the node its anchor names.
    RecursiveAlias,
    /// A second document in the stream.
    MultipleDocuments,
    /// Collections nested deeper than [`MAX_DEPTH`].
    TooDeep,
    /// Aliases that expand past [`MAX_EXPANDED_NODES`] nodes.
    AliasExpansion,
    /// An integer that does not fit in 64 bits.
    OutOfRange,
    /// More nodes, children or text than a tree's `u32` indexes hold (4 Gi each), or a plain
    /// scalar written longer than 128 MiB.
    TooLarge,
}

/// What the scanner (saphyr-parser 0.3.3) says of a tab in the indentation
/// columns, the only place it reports one: [`LoadErrorKind::TabIndentation`]
/// is these. The text is the scanner's, so a new scanner that words it
/// differently is caught by `a_tab_in_the_indentation_has_its_own_kind`.
const TAB_INDENTATION: [&str; 3] = [
    "while scanning a plain scalar, found a tab",
    "tab cannot be used as indentation",
    "tabs disallowed within this context (block indentation)",
];

/// A document that could not be read, and where.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{problem}")]
pub struct LoadError {
    /// What kind of failure.
    pub kind: LoadErrorKind,
    /// The problem, in words.
    pub problem: String,
    /// Where the problem is, when the text has a place for it.
    pub mark: Option<Mark>,
    /// What the parser was reading when it gave up, when that helps more
    /// than the place it stopped: the `[` or `{` that is never closed.
    pub note: Option<String>,
}

impl LoadError {
    fn new(kind: LoadErrorKind, problem: impl Into<String>, mark: Option<Mark>) -> Self {
        Self {
            kind,
            problem: problem.into(),
            mark,
            note: None,
        }
    }

    fn at(kind: LoadErrorKind, problem: impl Into<String>, mark: Mark) -> Self {
        Self::new(kind, problem, Some(mark))
    }

    fn from_scan(error: &ScanError, mark: Mark) -> Self {
        let kind = if TAB_INDENTATION.contains(&error.info()) {
            LoadErrorKind::TabIndentation
        } else {
            LoadErrorKind::Syntax
        };
        Self::at(kind, error.info(), mark)
    }
}

/// A document read from text: the text, for positions, and its root node (`None` for a stream
/// with no document: empty, or only comments). The document is its tree ([`crate::tree`]): one
/// arena that holds the nodes, the source and its line tables, so a cloned document or a
/// [`NodeRef`] costs one reference count.
#[derive(Debug, Clone)]
pub struct Document {
    tree: Arc<Tree>,
}

impl Document {
    /// A document whose root another reader built from `text` with [`crate::tree::Builder`]
    /// (TOML's, with the positions it holds), so spans and lines work the same as for YAML.
    #[must_use]
    pub fn from_tree(text: &str, root: &NodeRef) -> Self {
        let mut tree = root.tree().nodes_at(root.id());
        tree.set_source(text.strip_prefix('\u{feff}').unwrap_or(text).to_owned());
        Self {
            tree: Arc::new(tree),
        }
    }

    /// The root node.
    #[must_use]
    pub fn root_node(&self) -> Option<crate::tree::Node<'_>> {
        self.tree
            .root
            .map(|root| crate::tree::Node::new(&self.tree, root))
    }

    /// The root node, as an owning handle that keeps the document alive.
    #[must_use]
    pub fn root_ref(&self) -> Option<NodeRef> {
        self.root_node().map(crate::tree::Node::to_ref)
    }

    /// The text the document was read from, without its BOM.
    pub fn source(&self) -> &str {
        &self.tree.source
    }
}

pub use offsets::{CharOffsets, block_text, scalar_end, value_start};

/// Byte offsets the parser's marks turn into, proved with Verus (#2612).
mod offsets;

pub mod repair;
pub mod scalar;
pub mod span_map;

/// Reads `bytes`: UTF-8, then [`load`].
pub fn load_bytes(bytes: &[u8]) -> Result<Document, LoadError> {
    let text = utf8(bytes)?;
    load(text)
}

/// Reads `text` as one YAML 1.2 document. One leading byte order mark is
/// dropped first, so positions count from the first character after it.
pub fn load(text: &str) -> Result<Document, LoadError> {
    build(text, Builder::default())
}

/// Reads `bytes` as [`load_bytes`] does, except that a mapping that repeats a
/// key keeps every entry, in the order written, where [`load`] refuses it.
///
/// For a tool that edits values over their spans and must see each one as
/// written (`migrate vocab-scope`). [`tree::Node::get`](crate::tree::Node::get) finds the first entry; a
/// reader of values takes the last, as `merge::to_json` does.
pub fn load_bytes_keeping_repeated_keys(bytes: &[u8]) -> Result<Document, LoadError> {
    let text = utf8(bytes)?;
    load_keeping_repeated_keys(text)
}

/// Reads `text` as [`load`] does, keeping a repeated key's every entry
/// ([`load_bytes_keeping_repeated_keys`]).
pub fn load_keeping_repeated_keys(text: &str) -> Result<Document, LoadError> {
    build(
        text,
        Builder {
            keep_repeated_keys: true,
            ..Builder::default()
        },
    )
}

fn utf8(bytes: &[u8]) -> Result<&str, LoadError> {
    std::str::from_utf8(bytes).map_err(|error| {
        LoadError::new(
            LoadErrorKind::NotUtf8,
            format!("not UTF-8 at byte offset {}", error.valid_up_to()),
            None,
        )
    })
}

fn build(text: &str, mut builder: Builder) -> Result<Document, LoadError> {
    let source = text.strip_prefix('\u{feff}').unwrap_or(text).to_owned();
    builder.writer = Writer::for_source(source.len());
    let mut tree = builder.run(&source)?;
    tree.set_source(source);
    Ok(Document {
        tree: Arc::new(tree),
    })
}

/// A collection being built: where it starts, where its children start on the writer's
/// stack, and, for a mapping, the keys so far, each with the line it is first written on, so a
/// repeated key is found in constant time. Its anchor and sizes are in [`Accounts`].
#[derive(Debug, Default)]
struct Frame {
    start: Mark,
    /// The column of a block collection, from 0: what the indentation of a block scalar inside
    /// it counts from. A flow collection's is not read: a `|` in one is text.
    column: u32,
    base: usize,
    map: Option<HashMap<KeyId, usize>>,
}

/// A mapping key's identity: two keys are the same key when they are the same type and value,
/// as the YAML specification defines node equality (floats by their bits, so `.nan` equals
/// itself).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum KeyId {
    Null,
    Bool(bool),
    Int(i64),
    Float(u64),
    /// Kept inline: no allocation for a short key.
    Str(CompactString),
}

impl KeyId {
    fn of(key: KeyRef<'_>) -> Self {
        match key {
            KeyRef::Null => Self::Null,
            KeyRef::Bool(flag) => Self::Bool(flag),
            KeyRef::Int(integer) => Self::Int(integer),
            KeyRef::Float(bits) => Self::Float(bits),
            KeyRef::Str(text) => Self::Str(text.into()),
        }
    }
}

/// Assembles saphyr-parser's events into a tree's arena, in one iterative pass.
#[derive(Default)]
struct Builder {
    writer: Writer,
    /// The collections open, the anchors finished, and the nodes written and
    /// expanded (#2611). An anchor is registered only when its node is
    /// finished, so a tree has no cycle.
    accounts: Accounts<Frame>,
    documents: usize,
    root: Option<u32>,
    /// The block scalars written ([`Tree::blocks`]).
    blocks: Vec<(u32, Option<u32>)>,
    /// Keep every entry of a mapping that repeats a key, instead of failing
    /// with [`LoadErrorKind::DuplicateKey`].
    keep_repeated_keys: bool,
}

/// The column of `mark` from 0.
fn column_of(mark: Mark) -> u32 {
    u32::try_from(mark.column().saturating_sub(1)).unwrap_or(u32::MAX)
}

/// A tree past what its indexes hold, at `mark`.
fn too_large(mark: Mark) -> LoadError {
    LoadError::at(
        LoadErrorKind::TooLarge,
        "the document is too large to read: it holds more than 4 Gi nodes or bytes of text, \
         or a scalar longer than 128 MiB",
        mark,
    )
}

/// The core-schema type a tag names (`!!int`, or verbatim
/// `!<tag:yaml.org,2002:int>`), if it is one.
fn core_suffix(tag: &Tag) -> Option<&str> {
    if tag.is_yaml_core_schema() {
        return Some(&tag.suffix);
    }
    if tag.handle.is_empty() {
        return tag.suffix.strip_prefix("tag:yaml.org,2002:");
    }
    None
}

/// The non-specific tag `!`, which makes a scalar a string.
fn is_non_specific(tag: &Tag) -> bool {
    tag.handle.is_empty() && tag.suffix == "!"
}

/// A tag as it is written: `!!int`, `!local`, `!<uri>`.
fn tag_text(tag: &Tag) -> String {
    if let Some(suffix) = core_suffix(tag) {
        format!("!!{suffix}")
    } else if tag.handle.is_empty() {
        format!("!<{}>", tag.suffix)
    } else if tag.handle == "!" {
        format!("!{}", tag.suffix)
    } else {
        format!("{}{}", tag.handle, tag.suffix)
    }
}

/// Why a tag is refused: what a [`LoadError`] of kind
/// [`LoadErrorKind::Tag`] or [`LoadErrorKind::OutOfRange`] says, as data until
/// the loader places it.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
enum TagRefusal {
    /// An integer scalar that does not fit in 64 bits.
    #[error("the integer does not fit in 64 bits")]
    OutOfRange,
    /// A tag outside the core schema.
    #[error("the tag {tag} is not supported")]
    Unsupported { tag: String },
    /// A core tag on a scalar that is not of its type.
    #[error("'{shown}' is not a valid value for the tag {tag}")]
    WrongValue { shown: String, tag: String },
    /// A scalar's core tag on a collection.
    #[error("the tag {tag} cannot be used on a {collection}")]
    OnCollection {
        tag: String,
        collection: &'static str,
    },
}

impl TagRefusal {
    /// The kind of [`LoadError`] it becomes.
    const fn kind(&self) -> LoadErrorKind {
        match self {
            Self::OutOfRange => LoadErrorKind::OutOfRange,
            _ => LoadErrorKind::Tag,
        }
    }

    fn at(self, mark: Mark) -> LoadError {
        LoadError::at(self.kind(), self.to_string(), mark)
    }
}

/// Whether a collection may carry `tag`: none, `!`, or its own core tag.
fn collection_tag_fits(tag: Option<&Cow<'_, Tag>>, suffix: &str) -> Result<(), TagRefusal> {
    match tag.map(Cow::as_ref) {
        None => Ok(()),
        Some(tag) if is_non_specific(tag) || core_suffix(tag) == Some(suffix) => Ok(()),
        Some(tag) => Err(TagRefusal::OnCollection {
            tag: tag_text(tag),
            collection: if suffix == "seq" {
                "sequence"
            } else {
                "mapping"
            },
        }),
    }
}

/// A scalar's value under the core schema, its string borrowed from the event where it can be.
#[derive(Debug, Clone, PartialEq)]
enum Parsed<'t> {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(Cow<'t, str>),
}

/// A scalar's value under the core schema, or why its tag refuses it.
///
/// Untagged, a plain scalar is resolved by the core schema (`plain_value`),
/// and saphyr's [`Scalar`] resolves the others (a quoted scalar is a string).
/// With a core tag, the text is resolved as a plain scalar would be and must
/// give the tag's type (`!!int "42"` is 42, `!!int abc` is refused); an
/// integer is a valid `!!float`.
fn scalar_value<'t>(
    text: Cow<'t, str>,
    style: ScalarStyle,
    tag: Option<&Tag>,
) -> Result<Parsed<'t>, TagRefusal> {
    let Some(tag) = tag else {
        if style != ScalarStyle::Plain {
            return Ok(
                match Scalar::parse_from_cow_and_metadata(text, style, None) {
                    Some(scalar) => from_scalar(scalar),
                    None => Parsed::Null,
                },
            );
        }
        return plain_value(text);
    };
    if is_non_specific(tag) {
        return Ok(Parsed::Str(text));
    }
    let Some(suffix) = core_suffix(tag) else {
        return Err(TagRefusal::Unsupported { tag: tag_text(tag) });
    };
    if suffix == "str" {
        return Ok(Parsed::Str(text));
    }
    let shown = text.clone().into_owned();
    let resolved = resolve_plain(text);
    match (suffix, resolved) {
        ("int", value @ Parsed::Int(_))
        | ("float", value @ Parsed::Float(_))
        | ("bool", value @ Parsed::Bool(_))
        | ("null", value @ Parsed::Null) => Ok(value),
        #[expect(
            clippy::cast_precision_loss,
            reason = "`!!float 1` is the float nearest the integer"
        )]
        ("float", Parsed::Int(integer)) => Ok(Parsed::Float(integer as f64)),
        ("int" | "float" | "bool" | "null", _) => Err(TagRefusal::WrongValue {
            shown,
            tag: tag_text(tag),
        }),
        _ => Err(TagRefusal::Unsupported { tag: tag_text(tag) }),
    }
}

/// An untagged plain scalar's value under the core schema
/// (`core_schema::resolve`): a core integer is an `i64` or refused (never a
/// rounded float), text the core schema does not write as an integer
/// (`0x-A`) is never one, and an empty scalar is `null`.
fn plain_value(text: Cow<'_, str>) -> Result<Parsed<'_>, TagRefusal> {
    Ok(match core_schema::resolve(text.as_bytes()) {
        core_schema::Resolved::Null => Parsed::Null,
        core_schema::Resolved::Bool(flag) => Parsed::Bool(flag),
        core_schema::Resolved::Int(integer) => Parsed::Int(integer),
        core_schema::Resolved::Float(float) => Parsed::Float(float),
        core_schema::Resolved::Str => Parsed::Str(text),
        core_schema::Resolved::OutOfRange => return Err(TagRefusal::OutOfRange),
    })
}

/// A plain scalar's value under the core schema, as a core tag reads it: as
/// [`plain_value`], except that a core integer past 64 bits is the float
/// it writes, where it writes one (`!!float 99999999999999999999`), and a
/// string otherwise.
fn resolve_plain(text: Cow<'_, str>) -> Parsed<'_> {
    match core_schema::resolve(text.as_bytes()) {
        core_schema::Resolved::Null => Parsed::Null,
        core_schema::Resolved::Bool(flag) => Parsed::Bool(flag),
        core_schema::Resolved::Int(integer) => Parsed::Int(integer),
        core_schema::Resolved::Float(float) => Parsed::Float(float),
        core_schema::Resolved::Str => Parsed::Str(text),
        core_schema::Resolved::OutOfRange => match core_schema::float_of(text.as_bytes()) {
            Some(float) => Parsed::Float(float),
            None => Parsed::Str(text),
        },
    }
}

/// The core schema's plain scalars, as bytes: the grammar of each type
/// (YAML 1.2.2, 10.3.2), the classifier and its proof (#2611). Only a
/// float's value is read outside the proof, by `float_of`.
mod core_schema;

fn from_scalar(scalar: Scalar<'_>) -> Parsed<'_> {
    match scalar {
        Scalar::Null => Parsed::Null,
        Scalar::Boolean(flag) => Parsed::Bool(flag),
        Scalar::Integer(integer) => Parsed::Int(integer),
        Scalar::FloatingPoint(float) => Parsed::Float(float.into_inner()),
        Scalar::String(text) => Parsed::Str(text),
    }
}

/// Whether the `[` or `{` at character `at` of `source` is never closed:
/// its brackets counted to the end of the text, those in a quoted scalar
/// or a comment left out. An error inside a collection that closes later
/// names no bracket (B9). A quote opens a scalar only where a flow item
/// starts (after `[`, `{`, `,` or `:`), so an apostrophe in a plain
/// scalar (`[don't, x]`) is text; `''` in a single-quoted scalar is one
/// quote.
fn never_closes(source: &str, at: usize) -> bool {
    let mut depth = 0usize;
    let mut quote: Option<char> = None;
    let mut comment = false;
    let mut previous = ' ';
    // The last character outside blanks, a quoted scalar and a comment.
    let mut significant = ' ';
    let mut characters = source.chars().skip(at).peekable();
    while let Some(character) = characters.next() {
        if comment {
            comment = character != '\n' && character != '\r';
        } else if let Some(open) = quote {
            if character == open {
                if open == '\'' && characters.peek() == Some(&'\'') {
                    characters.next();
                } else {
                    quote = None;
                    significant = character;
                }
            } else if open == '"' && character == '\\' {
                characters.next();
            }
        } else {
            match character {
                '[' | '{' => depth += 1,
                ']' | '}' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return false;
                    }
                }
                '\'' | '"' if matches!(significant, '[' | '{' | ',' | ':') => {
                    quote = Some(character);
                }
                '#' if previous.is_whitespace() => comment = true,
                _ => {}
            }
            if !character.is_whitespace() && !comment && quote.is_none() {
                significant = character;
            }
        }
        previous = character;
    }
    true
}

/// The tab the scanner means when it reports one at `from`: the char index of the first tab
/// at or after `from` with only blanks before it on its line, within the
/// next lines. The scanner reports a tab used for indentation where it was
/// reading on the line before (B9: `4:14` for a tab at `5:1`).
fn tab_after(source: &str, from: Mark) -> Option<usize> {
    let mut previous = '\0';
    let mut indent = false;
    let mut breaks = 0;
    for (offset, character) in source.chars().skip(from.index()).enumerate() {
        match character {
            '\t' if indent || offset == 0 => return Some(from.index() + offset),
            // The `\n` of a CRLF: the line was counted at its `\r`.
            '\n' if previous == '\r' => {}
            '\n' | '\r' => {
                breaks += 1;
                if breaks > 2 {
                    return None;
                }
                indent = true;
            }
            ' ' | '\t' => {}
            _ => indent = false,
        }
        previous = character;
    }
    None
}

/// The first character YAML 1.2 does not allow in a stream (§5.1: C0
/// controls other than tab and line breaks, DEL, C1 controls other than NEL,
/// U+FFFE and U+FFFF), with its char index. saphyr reads them as text.
fn non_printable(source: &str) -> Option<(char, usize)> {
    source.chars().enumerate().find_map(|(index, character)| {
        let printable = matches!(character, '\t' | '\n' | '\r' | '\u{85}')
            || ('\u{20}'..='\u{7e}').contains(&character)
            || ('\u{a0}'..='\u{d7ff}').contains(&character)
            || ('\u{e000}'..='\u{fffd}').contains(&character)
            || character >= '\u{10000}';
        (!printable).then_some((character, index))
    })
}

impl Builder {
    /// The parser's `error`, placed where a person looks, with what it was
    /// reading (B9): a tab the scanner reports at the end of the line before
    /// it moves onto the tab, and a `[` or `{` still open is named.
    fn scan_error(&self, error: &ScanError, source: &str) -> LoadError {
        let mut marks = Marks::new(source);
        // An error at the end of the input is at the end of the stream, past
        // an open last line (#1659).
        let at = error.marker().index();
        let mark = if at >= source.chars().count() {
            marks.stream_end()
        } else {
            marks.mark(at)
        };
        let mut found = LoadError::from_scan(error, mark);
        if error.info().contains("tab")
            && let Some(tab) = tab_after(source, mark)
        {
            found.mark = Some(marks.mark(tab));
        }
        let open = self.accounts.innermost_first().find_map(|frame| {
            let start = frame.start;
            let opener = source.chars().nth(start.index())?;
            (matches!(opener, '[' | '{') && never_closes(source, start.index()))
                .then_some((opener, start))
        });
        if let Some((opener, start)) = open {
            found.note = Some(format!(
                "the `{opener}` opened at line {}, column {} is not closed",
                start.line(),
                start.column()
            ));
        }
        found
    }

    fn run(mut self, source: &str) -> Result<Tree, LoadError> {
        let mut marks = Marks::new(source);
        if let Some((character, index)) = non_printable(source) {
            let mark = marks.mark(index);
            return Err(LoadError::at(
                LoadErrorKind::Syntax,
                format!(
                    "the character U+{:04X} is not allowed in YAML",
                    u32::from(character)
                ),
                mark,
            ));
        }
        let length = source.chars().count();
        for event in Parser::new_from_str(source) {
            let (event, span) = event.map_err(|error| self.scan_error(&error, source))?;
            // What the end of the input closes (a block collection, the
            // document, the stream) is at the end of the stream; everything
            // the parser read is where it is in the text.
            let closed_by_the_end = span.start.index() == span.end.index()
                && span.end.index() >= length
                && matches!(
                    event,
                    Event::SequenceEnd | Event::MappingEnd | Event::DocumentEnd | Event::StreamEnd
                );
            let (start, end, from) = if closed_by_the_end {
                let end = marks.stream_end();
                (end, end, marks.byte())
            } else {
                let start = marks.mark(span.start.index());
                let from = marks.byte();
                (start, marks.mark(span.end.index()), from)
            };
            match event {
                Event::Nothing | Event::StreamStart | Event::StreamEnd | Event::DocumentEnd => {}
                Event::DocumentStart(_) => {
                    self.documents += 1;
                    if self.documents > 1 {
                        return Err(LoadError::at(
                            LoadErrorKind::MultipleDocuments,
                            "a file holds one YAML document; a second one starts here",
                            start,
                        ));
                    }
                }
                Event::Scalar(scanned, style, anchor, tag) => {
                    let form = self.form(style);
                    let at = value_start(source, from, marks.byte());
                    // A plain scalar with no text is a node nothing is written for. The parser
                    // marks it at its properties, or at the token after it, which is not its own.
                    let absent = style == ScalarStyle::Plain && scanned.is_empty();
                    let end = if absent && at == from { start } else { end };
                    let text = if absent {
                        String::new()
                    } else {
                        // The tokenizer says where the scalar is and how it is written; what it
                        // says is read by the reader `validate` places it with ([`scalar`]).
                        scalar::read_text(source, at, marks.byte(), form).ok_or_else(|| {
                            // The parser reads a comment that a tab starts as an empty
                            // line of the scalar; the text of any other scalar it takes
                            // is one the reader has a value for.
                            let problem = "a comment cannot stand between the lines of a \
                                               plain scalar";
                            LoadError::at(LoadErrorKind::Syntax, problem, start)
                        })?
                    };
                    self.scalar((text, style, anchor, tag), (start, end), form)?;
                }
                Event::Alias(id) => self.alias(id, start)?,
                Event::SequenceStart(anchor, tag) => {
                    collection_tag_fits(tag.as_ref(), "seq")
                        .map_err(|refusal| refusal.at(start))?;
                    let column = self.sequence_column(source, marks.byte(), end);
                    self.open(anchor, start, (column, false))?;
                }
                Event::MappingStart(anchor, tag) => {
                    collection_tag_fits(tag.as_ref(), "map")
                        .map_err(|refusal| refusal.at(start))?;
                    self.open(anchor, start, (column_of(end), true))?;
                }
                Event::SequenceEnd | Event::MappingEnd => self.close(end)?,
            }
        }
        if let Some((limit, heaviest)) = self.accounts.expanded_past() {
            return Err(LoadError::new(
                LoadErrorKind::AliasExpansion,
                format!(
                    "the aliases expand to more than {limit} nodes; write the repeated \
                     content once, or nest fewer aliases"
                ),
                heaviest.map(|(_, mark)| mark),
            ));
        }
        let mut tree = self.writer.finish(self.root);
        // Every node expands to at most the root's size, within `limit`: the bound a walk over
        // the document spends ([`crate::tree::Node::expansion_bound`]).
        tree.expansion = self.accounts.limit();
        tree.blocks = self.blocks;
        Ok(tree)
    }

    /// How a scalar of `style` is written: a block scalar with the column of the collection open.
    fn form(&self, style: ScalarStyle) -> Form {
        if matches!(style, ScalarStyle::Literal | ScalarStyle::Folded) {
            Form::Block(self.accounts.top().map(|frame| frame.column as usize))
        } else {
            Form::Flow
        }
    }

    /// The column of the sequence whose first `-` or `[` ends or starts at `end`, byte `at` of
    /// `source`. The parser marks a block sequence at its `-`, except one at its key's own
    /// column (`k:` over `- a`), which it marks past the `-`: that one has the key's.
    fn sequence_column(&self, source: &str, at: usize, end: Mark) -> u32 {
        let column = column_of(end);
        let Some(key) = self.accounts.top().filter(|frame| frame.map.is_some()) else {
            return column;
        };
        let before = source.as_bytes().get(..at).unwrap_or_default();
        let line = before.iter().rposition(|b| matches!(b, b'\n' | b'\r'));
        let dash = line.map_or(0, |at| at + 1) + key.column as usize;
        if before.get(dash) == Some(&b'-') {
            key.column
        } else {
            column
        }
    }

    /// A scalar event: its resolved value, and the text as written for a plain
    /// number, bool or null.
    fn scalar(
        &mut self,
        (text, style, anchor, tag): (String, ScalarStyle, usize, Option<Cow<'_, Tag>>),
        (start, end): (Mark, Mark),
        form: Form,
    ) -> Result<(), LoadError> {
        // A plain scalar's text is written once: it is the string's own text, or
        // the written text of a null, a boolean or a number.
        let written = if style == ScalarStyle::Plain {
            Some(self.writer.push_text(&text).map_err(|_| too_large(start))?)
        } else {
            None
        };
        let value = scalar_value(text.into(), style, tag.as_deref())
            .map_err(|refusal| refusal.at(start))?;
        let made = match &value {
            Parsed::Str(text) => {
                let text: &str = text;
                match written {
                    Some(range) if self.writer.text(range) == text => {
                        self.writer.string_at(range, start, end)
                    }
                    _ => self.writer.scalar(TreeScalar::Str(text), start, end, None),
                }
            }
            Parsed::Null => self.writer.scalar(TreeScalar::Null, start, end, written),
            Parsed::Bool(flag) => self
                .writer
                .scalar(TreeScalar::Bool(*flag), start, end, written),
            Parsed::Int(integer) => {
                self.writer
                    .scalar(TreeScalar::Int(*integer), start, end, written)
            }
            Parsed::Float(float) => {
                self.writer
                    .scalar(TreeScalar::Float(*float), start, end, written)
            }
        };
        let id = made.map_err(|_| too_large(start))?;
        if let Form::Block(column) = form {
            // A column is a mark's, a `u32`.
            let column = column.and_then(|column| u32::try_from(column).ok());
            self.blocks.push((id, column));
        }
        self.accounts.scalar(id, anchor);
        self.attach(id, start)
    }

    /// An alias event: the anchored node again, shared, and counted at its
    /// expanded size.
    fn alias(&mut self, id: usize, start: Mark) -> Result<(), LoadError> {
        let Some(node) = self.accounts.alias(id, start) else {
            return Err(LoadError::at(
                LoadErrorKind::RecursiveAlias,
                "an alias cannot refer to the node that contains it",
                start,
            ));
        };
        self.writer.share(node);
        self.attach(node, start)
    }

    /// The end of a sequence or a mapping: the collection is written and
    /// finished.
    fn close(&mut self, end: Mark) -> Result<(), LoadError> {
        // The parser pairs every end with its start.
        let Some((frame, closing)) = self.accounts.close() else {
            return Ok(());
        };
        let id = self
            .writer
            .close(frame.map.is_some(), frame.base, frame.start, end)
            .map_err(|_| too_large(frame.start))?;
        self.accounts.finish(id, closing);
        self.attach(id, frame.start)
    }

    fn open(
        &mut self,
        anchor: usize,
        start: Mark,
        (column, map): (u32, bool),
    ) -> Result<(), LoadError> {
        let frame = Frame {
            start,
            column,
            base: self.writer.begin(),
            map: map.then(HashMap::new),
        };
        if !self.accounts.open(anchor, frame) {
            return Err(LoadError::at(
                LoadErrorKind::TooDeep,
                format!("collections nest deeper than {MAX_DEPTH} levels"),
                start,
            ));
        }
        Ok(())
    }

    /// Attaches the node `id`, counted already, to the collection open, or as
    /// the root; `start` is where the text that names it starts (an alias's
    /// own position).
    fn attach(&mut self, id: u32, start: Mark) -> Result<(), LoadError> {
        let Some(frame) = self.accounts.top() else {
            self.root = Some(id);
            return Ok(());
        };
        if frame.map.is_some() && self.writer.pending(frame.base).is_multiple_of(2) {
            let Some(key) = self.writer.key(id) else {
                return Err(LoadError::at(
                    LoadErrorKind::ComplexKey,
                    "a mapping key must be a scalar, not a sequence or a mapping",
                    start,
                ));
            };
            if !self.keep_repeated_keys
                && let Some(mut frame) = self.accounts.replace_top(Frame::default())
            {
                let first = match frame.map.as_mut().map(|seen| seen.entry(KeyId::of(key))) {
                    Some(std::collections::hash_map::Entry::Occupied(first)) => Some(*first.get()),
                    Some(std::collections::hash_map::Entry::Vacant(slot)) => {
                        slot.insert(self.writer.start(id).line());
                        None
                    }
                    None => None,
                };
                self.accounts.replace_top(frame);
                if let Some(line) = first {
                    return Err(LoadError::at(
                        LoadErrorKind::DuplicateKey,
                        format!("the key '{key}' is repeated (first written on line {line})"),
                        start,
                    ));
                }
            }
        }
        self.writer.push_child(id);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_quoted_scalar_ends_at_its_closing_quote() {
        let cases = [
            ("'a'  # c", "'a'"),
            ("\"a\" # c", "\"a\""),
            ("'it''s' # c", "'it''s'"),
            ("\"a \\\" b\" # c", "\"a \\\" b\""),
            ("!!str 'a' # c", "!!str 'a'"),
            ("&x \"a\" # c", "&x \"a\""),
            ("&x !!str 'a' # c", "&x !!str 'a'"),
            ("'a\n  b'  # c", "'a\n  b'"),
            // A quote that ends the text, and an escape or a doubled quote at each place.
            ("'a'", "'a'"),
            ("\"\\\"b\" # c", "\"\\\"b\""),
            ("\"abc\\\"b\" # c", "\"abc\\\"b\""),
            ("'''b' # c", "'''b'"),
            ("'abc''b' # c", "'abc''b'"),
        ];
        for (text, scalar) in cases {
            assert_eq!(
                text.get(..scalar_end(text, 0, text.len())).unwrap(),
                scalar,
                "{text:?}"
            );
        }
        // A plain scalar, or a quote that never closes, keeps the end given.
        assert_eq!(scalar_end("plain # c", 0, 5), 5);
        assert_eq!(scalar_end("'open", 0, 5), 5);
        assert_eq!(scalar_end("\"open\\", 0, 6), 6);
        // Nothing to read: a start at the end given, or past the text.
        assert_eq!(scalar_end("'a'", 0, 0), 0);
        assert_eq!(scalar_end("'a'", 3, 9), 9);
        // Byte offsets: `é` and `ü` are two bytes each.
        let text = "é: 'ü' # c";
        assert_eq!(text.get(4..scalar_end(text, 4, text.len())).unwrap(), "'ü'");
        // Properties with multi-byte text, followed by blanks or not.
        for (text, scalar) in [
            ("!é \t'😀' # c", "!é \t'😀'"),
            ("&😀 !é \"é\" # c", "&😀 !é \"é\""),
            ("!é😀", "!é😀"),
        ] {
            assert_eq!(
                text.get(..scalar_end(text, 0, text.len())).unwrap(),
                scalar,
                "{text:?}"
            );
        }
        // An escape before a multi-byte char skips one byte of it, which
        // is never a quote; a start inside a char or past the text keeps
        // the end given.
        let text = "\"a\\é\" # c";
        assert_eq!(
            text.get(..scalar_end(text, 0, text.len())).unwrap(),
            "\"a\\é\""
        );
        assert_eq!(scalar_end("é'a'", 1, 6), 6);
        assert_eq!(scalar_end("'a'", 9, 3), 3);
        // An empty value's tag ends at its line: the quoted key on the next
        // line (`a: !!str` over `'b': 1`) is not its scalar.
        for text in ["!!str\n  'b': 1", "!!str\r\n  'b': 1", "!!str\r  'b': 1"] {
            assert_eq!(scalar_end(text, 0, 5), 5, "{text:?}");
        }
    }

    /// A value starts past its properties, on their line or a later one, and past the comments
    /// between them (#4302).
    #[test]
    fn a_value_starts_past_its_tag_and_anchor() {
        for (text, value) in [
            ("'a'", "'a'"),
            ("plain", "plain"),
            ("#a", "#a"),
            ("!!str 'a'", "'a'"),
            ("&x\t !!str a", "a"),
            ("!!str\n  'a'", "'a'"),
            ("!!str\r\n  'a'", "'a'"),
            ("&x\r!!str\r'a'", "'a'"),
            ("!!str # why\n  'a'", "'a'"),
            ("&x # one\n  # !two\r\n !!str # &three\r  \"a\"", "\"a\""),
            ("!a#b 'c'", "'c'"),
            ("!!str '#a'", "'#a'"),
            ("!é \t'😀'", "'😀'"),
            ("&x", ""),
        ] {
            let at = value_start(text, 0, text.len());
            assert_eq!(text.get(at..).unwrap(), value, "{text:?}");
            // And its end is the closing quote, whatever follows.
            if value.starts_with(['\'', '"']) {
                let more = format!("{text} # c");
                assert_eq!(scalar_end(&more, 0, more.len()), text.len(), "{text:?}");
            }
        }
        // Never past the node's end, nor the text's.
        assert_eq!(value_start("!!str\n'b': 1", 0, 5), 5);
        assert_eq!(value_start("!!str  'b'", 0, 6), 6);
        assert_eq!(value_start("!a", 0, 9), 2);
        assert_eq!(value_start("!a", 9, 3), 9);
    }

    /// The text of a block scalar, without its header, its indentation and the blanks and line
    /// breaks after it (#4324).
    #[test]
    fn a_block_scalars_text_is_past_its_header() {
        for (block, text) in [
            ("|\n  a\n", Some("a")),
            (">-2 # keep\n  a # b\n", Some("a # b")),
            ("|\r\n\t\r\n  a\r\n\r\n", Some("a")),
            ("|\r a b \t", Some("a b")),
            ("|+\n é\n  ü\n\n", Some("é\n  ü")),
            ("|\n  a", Some("a")),
            ("|", None),
            ("| # keep", None),
            ("|\n", None),
            ("|\n \t\r\n", None),
            ("a\n b", None),
            ("'|\n b'", None),
            ("", None),
        ] {
            let found = block_text(block, 0, block.len());
            assert_eq!(
                found.map(|(from, to)| block.get(from..to).unwrap()),
                text,
                "{block:?}"
            );
        }
        // Never past the node's end, nor the text's.
        assert_eq!(block_text("|\n abc", 0, 5), Some((3, 5)));
        assert_eq!(block_text("|\n abc", 0, 9), Some((3, 6)));
        assert_eq!(block_text("|\n abc", 0, 3), None);
        assert_eq!(block_text("|\n abc", 9, 9), None);
        assert_eq!(block_text("x: |\n a", 3, 7), Some((6, 7)));
    }

    #[test]
    fn char_offsets_are_char_boundaries_clamped_to_the_end() {
        let text = "aé😀b";
        let offsets = CharOffsets::new(text);
        let bytes: Vec<usize> = (0..7).map(|index| offsets.byte(index)).collect();
        assert_eq!(bytes, [0, 1, 3, 7, 8, 8, 8]);
        assert!(bytes.iter().all(|&at| text.is_char_boundary(at)));
        assert_eq!(CharOffsets::new("").byte(3), 0);
    }

    use super::*;
    use crate::tree::Value;

    /// A position past what three `u32`s hold reads as the last one; any
    /// other reads back as made.
    #[test]
    fn a_mark_keeps_its_position_and_saturates_past_u32() {
        let mark = Mark::new(16, 3, 5);
        assert_eq!((mark.index(), mark.line(), mark.column()), (16, 3, 5));
        let last = u32::MAX as usize;
        let far = Mark::new(usize::MAX, last + 1, 1);
        assert_eq!((far.index(), far.line(), far.column()), (last, last, 1));
    }

    #[test]
    fn deep_nesting_is_refused_without_recursion() {
        // saphyr-parser stops flow collections at 256 levels itself.
        let flow = format!("{}{}", "[".repeat(20_000), "]".repeat(20_000));
        assert_eq!(load(&flow).unwrap_err().kind, LoadErrorKind::Syntax);
        // Block sequences, `- - - x`, are bounded here.
        let block = format!("{}x\n", "- ".repeat(MAX_DEPTH + 1));
        assert_eq!(load(&block).unwrap_err().kind, LoadErrorKind::TooDeep);
        let ok = format!("{}x\n", "- ".repeat(MAX_DEPTH));
        drop(load(&ok).unwrap());
    }

    #[test]
    fn aliases_share_one_node() {
        let document = load("a: &x [1, 2]\nb: *x\n").unwrap();
        let root = document.root_node().unwrap();
        assert!(root.get("a").unwrap().is_same(root.get("b").unwrap()));
    }

    /// Nested aliases, each level repeating the one before ten times.
    fn laughs(levels: usize) -> String {
        let mut text = "l0: &l0 [a, a, a, a, a, a, a, a, a, a]\n".to_owned();
        for level in 1..=levels {
            let previous = format!("*l{}", level - 1);
            let items = [previous.as_str(); 10].join(", ");
            text.push_str(&format!("l{level}: &l{level} [{items}]\n"));
        }
        text
    }

    #[test]
    fn aliases_that_expand_past_the_budget_are_refused() {
        // #1927: nine levels would copy out a billion nodes.
        let text = laughs(9);
        // Never `unwrap_err`: on a regression its panic would `Debug` the
        // billion-node tree instead of failing.
        let Err(error) = load(&text) else {
            panic!("nine levels of nested aliases loaded");
        };
        assert_eq!(error.kind, LoadErrorKind::AliasExpansion);
        let mark = error.mark.unwrap();
        // The heaviest alias: the first one of the last line.
        assert_eq!((mark.line(), mark.column()), (10, 10));
        assert!(error.problem.contains("100000"), "{}", error.problem);
        // Three levels (about 1,500 nodes) stay well within it.
        drop(load(&laughs(3)).unwrap());
    }

    #[test]
    fn a_large_document_without_nested_aliases_loads() {
        // Past `MAX_EXPANDED_NODES` written nodes, with one alias used once
        // each: the budget grows with the text.
        let mut text = String::from("base: &base {k: v}\nitems:\n");
        for item in 0..20_000 {
            text.push_str(&format!("  - {{n: {item}, b: *base}}\n"));
        }
        drop(load(&text).unwrap());
    }

    #[test]
    fn a_recursive_alias_is_refused() {
        let error = load("a: &x [*x]\n").unwrap_err();
        assert_eq!(error.kind, LoadErrorKind::RecursiveAlias);
        // To an anchor still open further out, and to a name defined again
        // by the collection still open (saphyr gives it a new id).
        for text in ["a: &x {b: [c, *x]}\n", "a: &x 1\nb: &x [*x]\n"] {
            let error = load(text).unwrap_err();
            assert_eq!(error.kind, LoadErrorKind::RecursiveAlias, "{text}");
        }
        // The name's earlier, finished node is still an alias's once the
        // collection that defines it again is finished.
        let document = load("a: &x 1\nb: [*x]\nc: &x [2]\nd: *x\n").unwrap();
        let root = document.root_node().unwrap();
        assert!(root.get("c").unwrap().is_same(root.get("d").unwrap()));
    }

    #[test]
    fn keys_are_equal_by_type_and_value() {
        let same_key = |a: KeyRef<'_>, b: KeyRef<'_>| KeyId::of(a) == KeyId::of(b);
        let float = |f: f64| KeyRef::Float(f.to_bits());
        assert!(same_key(KeyRef::Bool(true), KeyRef::Bool(true)));
        assert!(!same_key(KeyRef::Bool(true), KeyRef::Int(1)));
        assert!(!same_key(float(1.0), KeyRef::Int(1)));
        assert!(same_key(float(f64::NAN), float(f64::NAN)));
        assert!(!same_key(float(0.0), float(-0.0)));
        assert!(!same_key(KeyRef::Str("1"), KeyRef::Int(1)));
        for text in ["[a]: 1\n", "{a: 1}: 2\n", "? [x]\n: 1\n"] {
            assert_eq!(
                load(text).unwrap_err().kind,
                LoadErrorKind::ComplexKey,
                "{text}"
            );
        }
        // An alias key is compared as its anchor is, and placed where the alias is.
        let error = load("a: &k b\nb: 1\n*k : 2\n").unwrap_err();
        assert_eq!(error.kind, LoadErrorKind::DuplicateKey);
        assert_eq!(error.mark.map(|m| (m.line(), m.column())), Some((3, 1)));
        let error = load("true: 1\nTrue: 2\n").unwrap_err();
        assert_eq!(error.kind, LoadErrorKind::DuplicateKey);
        assert_eq!(error.mark.map(|m| (m.line(), m.column())), Some((2, 1)));
        assert!(error.problem.contains("first written on line 1"), "{error}");
    }

    #[test]
    fn a_syntax_error_is_placed_where_a_person_looks_and_names_what_is_open() {
        // B9 (smoke test): a tab indenting line 5 was reported at the end
        // of line 4; an unclosed `[` had no note; the repeated key read as
        // one run-on sentence once a place was added.
        let tab =
            load("name: X\nconfigurations:\n  splunk:\n    enabled: true\n\tstatus: STAGING\n")
                .unwrap_err();
        assert!(tab.problem.contains("tab"), "{tab}");
        assert_eq!(tab.mark.map(|m| (m.line(), m.column())), Some((5, 1)));
        // The same with CRLF line endings, as an editor on Windows writes it.
        let crlf = load(
            "name: X\r\nconfigurations:\r\n  splunk:\r\n    enabled: true\r\n\tstatus: STAGING\r\n",
        )
        .unwrap_err();
        assert!(crlf.problem.contains("tab"), "{crlf}");
        assert_eq!(crlf.mark.map(|m| (m.line(), m.column())), Some((5, 1)));
        let unclosed = load(
            "name: X\nmetadata:\n  uuid: u\n  tags: [a, b\nresponse:\n  alert_severity: High\n",
        )
        .unwrap_err();
        assert_eq!(
            unclosed.note.as_deref(),
            Some("the `[` opened at line 4, column 9 is not closed")
        );
        let mapping = load("a: {x: 1\nb: 2\n").unwrap_err();
        assert_eq!(
            mapping.note.as_deref(),
            Some("the `{` opened at line 1, column 4 is not closed")
        );
        // A block that fails names no bracket, nor does a collection that
        // closes after the error.
        assert_eq!(load("a: 'x\n").unwrap_err().note, None);
        let closed = load("a: [x: y: z]\n").unwrap_err();
        assert_eq!(closed.note, None, "{closed}");
        // An apostrophe in a plain scalar opens no quote: the `]` after it
        // still closes the `[`; a quoted `]` does not.
        let apostrophe = load("a: [don't, x: y: z]\n").unwrap_err();
        assert_eq!(apostrophe.note, None, "{apostrophe}");
        let quoted = load("a: ['it''s ]', \"\\\" ]\", x: y: z]\n").unwrap_err();
        assert_eq!(quoted.note, None, "{quoted}");
        let open = load("a: [don't, b\nc: 1\n").unwrap_err();
        assert_eq!(
            open.note.as_deref(),
            Some("the `[` opened at line 1, column 4 is not closed")
        );
        let repeated = load("a: 1\nb: 2\na: 3\n").unwrap_err();
        assert_eq!(
            repeated.problem,
            "the key 'a' is repeated (first written on line 1)"
        );
    }

    #[test]
    fn keeping_repeated_keys_keeps_every_entry_in_order() {
        let text = "a: 1\nb: 2\na: 3\n";
        assert_eq!(load(text).unwrap_err().kind, LoadErrorKind::DuplicateKey);
        let document = load_bytes_keeping_repeated_keys(text.as_bytes()).unwrap();
        let root = document.root_node().unwrap();
        let Value::Map(entries) = root.value() else {
            panic!("a mapping")
        };
        let written: Vec<(String, String)> = entries
            .iter()
            .map(|entry| (entry.key.to_string(), entry.value.to_string()))
            .collect();
        assert_eq!(
            written,
            [("a", "1"), ("b", "2"), ("a", "3")].map(|(k, v)| (k.to_owned(), v.to_owned()))
        );
        assert_eq!(root.get("a").unwrap().value(), Value::Int(1));
        // A collection is still never a key, and other faults still fail.
        assert_eq!(
            load_keeping_repeated_keys("? [x]\n: 1\n").unwrap_err().kind,
            LoadErrorKind::ComplexKey
        );
        assert_eq!(
            load_bytes_keeping_repeated_keys(b"a: \xff\n")
                .unwrap_err()
                .kind,
            LoadErrorKind::NotUtf8
        );
    }

    #[test]
    fn a_large_mapping_loads_in_linear_time() {
        // A linear scan per key took 22 s for 40 000 keys in a debug build;
        // with a hash set this takes well under a second.
        let mut text = String::new();
        for key in 0..200_000 {
            text.push_str(&format!("k{key}: {key}\n"));
        }
        let started = std::time::Instant::now();
        let document = load(&text).unwrap();
        let elapsed = started.elapsed();
        let Value::Map(entries) = document.root_node().unwrap().value() else {
            panic!()
        };
        assert_eq!(entries.len(), 200_000);
        assert!(elapsed.as_secs() < 30, "{elapsed:?}");
        text.push_str("k123456: again\n");
        let error = load(&text).unwrap_err();
        assert_eq!(error.kind, LoadErrorKind::DuplicateKey);
        assert!(
            error.problem.contains("first written on line 123457"),
            "{error}"
        );
    }

    #[test]
    fn positions_are_one_based_code_points() {
        let document = load("é: 1\nb: [x, 'y']\n").unwrap();
        let root = document.root_node().unwrap();
        let b = root.get("b").unwrap();
        let Value::Seq(items) = b.value() else {
            panic!("{b:?}")
        };
        let y = items.get(1).unwrap();
        assert_eq!((y.start().line(), y.start().column()), (2, 8));
        assert_eq!((y.end().line(), y.end().column()), (2, 11));
        let one = root.get("é").unwrap();
        assert_eq!((one.start().line(), one.start().column()), (1, 4));
    }

    /// The value of `a`, as `Debug` writes it (the document goes with the call).
    fn value_of(text: &str) -> String {
        let document = load(text).unwrap();
        format!(
            "{:?}",
            document.root_node().unwrap().get("a").unwrap().value()
        )
    }

    fn written(value: Value<'_>) -> String {
        format!("{value:?}")
    }

    #[test]
    fn a_sign_after_the_base_prefix_is_a_string() {
        for text in [
            "0x-A",
            "0x+A",
            "0o-7",
            "0o+7",
            "0x-8000000000000000",
            "-0x1",
        ] {
            assert_eq!(
                value_of(&format!("a: {text}\n")),
                written(Value::Str(text)),
                "{text}"
            );
        }
        assert_eq!(value_of("a: 0x1F\n"), written(Value::Int(31)));
        assert_eq!(value_of("a: 0o17\n"), written(Value::Int(15)));
        assert_eq!(value_of("a: +12\n"), written(Value::Int(12)));
        for text in ["a: !!int 0x-A\n", "a: !!int 0o+7\n", "a: !!float 0x-A\n"] {
            let error = load(text).unwrap_err();
            assert_eq!(error.kind, LoadErrorKind::Tag, "{text}");
        }
        assert_eq!(value_of("a: !!int 0x10\n"), written(Value::Int(16)));
    }

    /// #1950: the loader picks a refusal's kind from its variant, not from
    /// its words, and the words are what they were.
    #[test]
    fn a_tag_refusal_names_its_kind_and_keeps_its_words() {
        let cases = [
            (
                "a: !!int abc\n",
                LoadErrorKind::Tag,
                "'abc' is not a valid value for the tag !!int",
            ),
            (
                "a: !!set x\n",
                LoadErrorKind::Tag,
                "the tag !!set is not supported",
            ),
            (
                "a: !!str\n  - x\n",
                LoadErrorKind::Tag,
                "the tag !!str cannot be used on a sequence",
            ),
            (
                "a: !!seq\n  b: 1\n",
                LoadErrorKind::Tag,
                "the tag !!seq cannot be used on a mapping",
            ),
            (
                "a: 12345678901234567890\n",
                LoadErrorKind::OutOfRange,
                "the integer does not fit in 64 bits",
            ),
        ];
        for (text, kind, words) in cases {
            let error = load(text).unwrap_err();
            assert_eq!(
                (error.kind, error.problem.as_str()),
                (kind, words),
                "{text}"
            );
        }
    }

    /// saphyr's reading of a plain scalar, with the core integer grammar on
    /// top: the loader's resolution before its classifier was proved (#2611).
    fn saphyr_plain(text: &str, tagged: bool) -> Result<Parsed<'_>, TagRefusal> {
        fn digits(text: &str, radix: u32) -> bool {
            !text.is_empty() && text.chars().all(|c| c.is_digit(radix))
        }
        if text.is_empty() {
            return Ok(Parsed::Null);
        }
        let core = if let Some(rest) = text.strip_prefix("0o") {
            digits(rest, 8)
        } else if let Some(rest) = text.strip_prefix("0x") {
            digits(rest, 16)
        } else {
            digits(text.strip_prefix(['-', '+']).unwrap_or(text), 10)
        };
        let read = from_scalar(Scalar::parse_from_cow(Cow::Borrowed(text)));
        Ok(match (core, read) {
            (true, value @ Parsed::Int(_)) => value,
            (true, value) if tagged => match value {
                Parsed::Str(_) => Parsed::Str(Cow::Borrowed(text)),
                value => value,
            },
            (true, _) => return Err(TagRefusal::OutOfRange),
            (false, Parsed::Int(_) | Parsed::Str(_)) => Parsed::Str(Cow::Borrowed(text)),
            (false, value) => value,
        })
    }

    /// The same value, a NaN equal to a NaN.
    fn same(left: &Result<Parsed<'_>, TagRefusal>, right: &Result<Parsed<'_>, TagRefusal>) -> bool {
        match (left, right) {
            (Ok(Parsed::Float(a)), Ok(Parsed::Float(b))) => a.to_bits() == b.to_bits(),
            _ => left == right,
        }
    }

    #[test]
    fn the_core_schema_classifier_agrees_with_saphyr_on_core_text() {
        // Every text of up to four characters over an alphabet that writes
        // each form, then longer ones: the proved classifier types a plain
        // scalar as saphyr's reading did, except where saphyr leaves the
        // core schema.
        let alphabet = [
            '0', '1', '7', '9', 'a', 'A', 'e', 'E', 'f', 'F', 'x', 'o', '.', '+', '-', 'i', 'n',
            'N', '~', ' ', '_',
        ];
        let mut texts: Vec<String> = vec![String::new()];
        let mut frontier = texts.clone();
        for _ in 0..4 {
            let mut next = Vec::new();
            for text in &frontier {
                for c in alphabet {
                    next.push(format!("{text}{c}"));
                }
            }
            texts.extend(next.iter().cloned());
            frontier = next;
        }
        for word in [
            "null",
            "Null",
            "NULL",
            "nULL",
            "true",
            "True",
            "TRUE",
            "tRUE",
            "false",
            "False",
            "FALSE",
            "fALSE",
            ".inf",
            ".Inf",
            ".INF",
            "+.inf",
            "-.Inf",
            "+.INF",
            ".iNF",
            ".nan",
            ".NaN",
            ".NAN",
            "-.nan",
            "+.nan",
            "inf",
            "nan",
            "infinity",
            "1e10",
            "-1.5E-3",
            "+.5",
            "1.",
            ".5e+7",
            "1e",
            "1e+",
            "9223372036854775807",
            "9223372036854775808",
            "-9223372036854775808",
            "-9223372036854775809",
            "+9223372036854775807",
            "0x7FFFFFFFFFFFFFFF",
            "0x8000000000000000",
            "0o777777777777777777777",
            "0o1000000000000000000000",
            "12345678901234567890",
            "0xFFFFFFFFFFFFFFFFFFFF",
            "0x-A",
            "0o+7",
            "+-5",
            "-+5",
            "0b101",
            "1_000",
            "١٢",
            "1.5.5",
        ] {
            texts.push(word.to_owned());
        }
        for text in &texts {
            for tagged in [false, true] {
                let ours = if tagged {
                    Ok(resolve_plain(Cow::Borrowed(text)))
                } else {
                    plain_value(Cow::Borrowed(text))
                };
                let theirs = saphyr_plain(text, tagged);
                assert!(
                    same(&ours, &theirs),
                    "{text:?} tagged={tagged}: {ours:?} != {theirs:?}"
                );
            }
        }
    }

    #[test]
    fn an_integer_beyond_64_bits_is_out_of_range() {
        for text in [
            "a: 12345678901234567890\n",
            "a: -9223372036854775809\n",
            "a: 0xFFFFFFFFFFFFFFFFFFFF\n",
        ] {
            let error = load(text).unwrap_err();
            assert_eq!(error.kind, LoadErrorKind::OutOfRange, "{text}");
            assert_eq!(error.problem, "the integer does not fit in 64 bits");
            assert_eq!(error.mark.map(|m| (m.line(), m.column())), Some((1, 4)));
        }
    }

    #[test]
    fn a_tab_in_the_indentation_has_its_own_kind() {
        // The scanner's three words for it (saphyr-parser 0.3.3) are one kind, so
        // a caller never reads the text; a scanner that words one differently
        // fails here, not in a help text.
        let mut seen = std::collections::BTreeSet::new();
        for text in [
            "name: A\n\tindent: tab\n",
            "a:\n\tb: 1\n",
            "a:\n  - b\n\t- c\n",
            "a: [\n\tb]\n",
            "a:\n \tb: 1\n",
            "\ta: 1\n",
            "a:\n  b: \"x\n\ty\"\n",
            "a:\n  b: 'x\n\ty'\n",
        ] {
            let Err(error) = load(text) else { continue };
            if TAB_INDENTATION.contains(&error.problem.as_str()) {
                assert_eq!(error.kind, LoadErrorKind::TabIndentation, "{text:?}");
                seen.insert(error.problem);
            } else {
                assert_ne!(error.kind, LoadErrorKind::TabIndentation, "{text:?}");
            }
        }
        assert_eq!(seen.len(), TAB_INDENTATION.len(), "{seen:?}");
        // A syntax error that is not a tab in the indentation stays one.
        assert_eq!(load("a: [1\n").unwrap_err().kind, LoadErrorKind::Syntax);
    }

    #[test]
    fn marks_count_lines_and_columns_from_the_text() {
        let text = "a\r\nbé\rc\nd";
        let mut marks = Marks::new(text);
        let mut at = |index: usize| {
            let mark = marks.mark(index);
            (mark.index(), mark.line(), mark.column())
        };
        assert_eq!(at(0), (0, 1, 1));
        assert_eq!(at(4), (4, 2, 2));
        assert_eq!(at(6), (6, 3, 1));
        assert_eq!(at(8), (8, 4, 1));
        // Back, from the start again.
        assert_eq!(at(3), (3, 2, 1));
        // The `\n` of a CRLF is on its `\r`'s line.
        assert_eq!(at(2), (2, 1, 3));
        // Past the end: the end.
        assert_eq!(at(99), (9, 4, 2));
        assert_eq!(Marks::new("").mark(5).index(), 0);
    }

    #[test]
    fn the_end_of_the_stream_ends_an_open_last_line() {
        let at = |mark: Mark| (mark.index(), mark.line(), mark.column());
        // An error at the end of the input is past an open last line (#1659),
        // and at the end of a closed one.
        for (text, expected) in [
            ("name: [", (7, 2, 1)),
            ("name: [\n", (8, 2, 1)),
            ("name: [\r", (8, 2, 1)),
            ("a: 1\r\nb: [x", (11, 3, 1)),
            ("a: &x 1\nb", (9, 3, 1)),
        ] {
            let error = load(text).unwrap_err();
            assert_eq!(error.mark.map(at), Some(expected), "{text:?}");
        }
        // A block mapping the end of the input closes ends there; the last
        // scalar ends where its text does, on its line.
        let document = load("a: b").unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(at(root.end()), (4, 2, 1));
        let value = root.get("a").unwrap();
        assert_eq!((at(value.start()), at(value.end())), ((3, 1, 4), (4, 1, 5)));
        let document = load("a: b\n").unwrap();
        assert_eq!(at(document.root_node().unwrap().end()), (5, 2, 1));
        // An empty item keeps its place on its line.
        let document = load("- ").unwrap();
        let Value::Seq(items) = document.root_node().unwrap().value() else {
            panic!("a sequence");
        };
        assert_eq!(at(items.get(0).unwrap().start()), (2, 1, 3));
    }

    #[test]
    fn marks_give_the_end_of_the_stream() {
        let end = |text: &str| {
            let mark = Marks::new(text).stream_end();
            (mark.index(), mark.line(), mark.column())
        };
        assert_eq!(end(""), (0, 1, 1));
        assert_eq!(end("ab"), (2, 2, 1));
        assert_eq!(end("ab\n"), (3, 2, 1));
        assert_eq!(end("ab\r"), (3, 2, 1));
        assert_eq!(end("a\r\nbé"), (5, 3, 1));
    }

    #[test]
    fn a_forbidden_character_is_placed_by_line_and_column() {
        let error = load("a: 1\r\nb: 2\r\nc: x\u{1}\r\n").unwrap_err();
        assert_eq!(error.kind, LoadErrorKind::Syntax);
        let mark = error.mark.unwrap();
        assert_eq!((mark.line(), mark.column(), mark.index()), (3, 5, 16));
        let error = load("a: 1\rb: \u{7f}\n").unwrap_err();
        let mark = error.mark.unwrap();
        assert_eq!((mark.line(), mark.column()), (2, 4));
    }

    #[test]
    fn a_block_scalar_keeps_its_line_break_before_a_last_blank_line() {
        for (text, expected) in [
            ("a: |\n  x\n ", "x\n"),
            ("a: >\n  x\n ", "x\n"),
            ("a: |\n  x\n  y\n ", "x\ny\n"),
            ("a: |\n  x\r\n ", "x\n"),
            ("a: |\n  x\n\t", "x\n"),
            ("a: |\n  x\nb: 1", "x\n"),
            ("a: |\n  x\n# c", "x\n"),
            ("a: |\n  x", "x"),
            ("a: |\n  x\n  y", "x\ny"),
            ("a: >\n  x\n  y", "x y"),
        ] {
            assert_eq!(value_of(text), written(Value::Str(expected)), "{text:?}");
        }
        let document = load("- |\n  x\n ").unwrap();
        let Value::Seq(items) = document.root_node().unwrap().value() else {
            panic!()
        };
        assert_eq!(items.get(0).unwrap().value(), Value::Str("x\n"));
    }

    #[test]
    fn display_writes_yaml_scalars() {
        assert_eq!(Value::Null.to_string(), "null");
        assert_eq!(Value::Bool(true).to_string(), "true");
        assert_eq!(Value::Float(1.0).to_string(), "1.0");
        assert_eq!(Value::Float(f64::NEG_INFINITY).to_string(), "-.inf");
        assert_eq!(Value::Float(f64::NAN).to_string(), ".nan");
    }

    #[test]
    fn a_tab_is_found_where_it_indents_or_starts_the_search() {
        let at = |text: &str, from: usize| tab_after(text, Mark::new(from, 1, 1));
        // A tab at the start of the search.
        assert_eq!(at("\tx", 0), Some(0));
        assert_eq!(at("ab\tx", 2), Some(2));
        // A tab after text on the same line is not indentation, and not the start.
        assert_eq!(at("a\tb", 0), None);
        assert_eq!(at("ab\tx", 0), None);
        // Indentation on a following line, after blanks.
        assert_eq!(at("a\n \tb", 0), Some(3));
        assert_eq!(at("a\n\tb", 0), Some(2));
        // A CRLF is one break: two of them are two, so a tab after the second is in reach.
        assert_eq!(at("a\r\n\r\n\tb", 0), Some(5));
        // A third break is out of reach.
        assert_eq!(at("a\r\n\r\n\r\n\tb", 0), None);
        assert_eq!(at("a\n\n\n\tb", 0), None);
    }
}
