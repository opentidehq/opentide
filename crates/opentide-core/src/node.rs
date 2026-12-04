//! The YAML node tree: the one YAML reader of the workspace. opentide-schema
//! converts a model from it (UC-1.2, #808, re-exported as
//! `opentide_schema::node`), and opentide-analysis reads Tide objects with it
//! (#850). It lives here, at the bottom layer, so that every engine crate,
//! published or not, reads YAML the same way.
//!
//! The text is read as **YAML 1.2** with the core schema, by the saphyr
//! project's crates: [`saphyr_parser`] turns the text into events, each with
//! its span, and [`saphyr::Scalar`] resolves each plain scalar (`true`, `null`,
//! `0x1f`, `.inf`, `1.5`; everything else is a string). This module only
//! assembles the events into a tree that keeps every node's position, and
//! refuses what an object file must not hold:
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

mod locate;

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::Arc;

use saphyr::{Scalar, ScalarStyle, Tag};
use saphyr_parser::{Event, Parser, ScanError};

use crate::tree::{KeyRef, NodeRef, Scalar as TreeScalar, Tree, Writer};

/// A `String` that keeps up to 24 bytes inline ([`compact_str`]): what a mapping key is
/// compared by while a document is read.
pub use compact_str::CompactString;
pub(crate) use locate::split_lines;
pub use locate::{Locator, Span};

/// How deeply collections may nest. A Tide object nests a dozen levels; the
/// bound keeps every walk over a tree (comparison, cloning, writing) far from
/// the stack's limit.
pub const MAX_DEPTH: usize = 512;

/// How many nodes a document may hold once every alias is expanded, unless
/// [`EXPANSION_FACTOR`] times the nodes written is more. A Tide object holds
/// a few hundred; nested aliases that repeat each other ten times reach this
/// at five levels, where copying the tree out takes about half a second
/// and each further level ten times longer (#1927).
pub const MAX_EXPANDED_NODES: u64 = 100_000;

/// How many times its written size a document past [`MAX_EXPANDED_NODES`]
/// may expand to, so a large file without nested aliases still loads.
pub const EXPANSION_FACTOR: u64 = 10;

pub use mark::Mark;

/// [`Mark`], in a module of its own: its fields are private to the rest of
/// `node` too.
mod mark {
    use vstd::prelude::*;

    verus! {

    /// A position in the document: lines and columns from 1, columns in Unicode
    /// code points, as the CLI prints them.
    ///
    /// Kept as three `u32`s, 12 bytes where `usize`s took 24: every node holds
    /// two, and a workspace holds a hundred thousand nodes (#1071). A document
    /// past 4 Gi code points or lines is far beyond what opentide reads; its
    /// positions there would read as the last one.
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
    pub struct Mark {
        index: u32,
        line: u32,
        column: u32,
    }

    } // verus!

    impl Mark {
        /// The position at `index` (in code points), on `line` (from 1), in
        /// `column` (from 1, in code points).
        pub fn new(index: usize, line: usize, column: usize) -> Self {
            let small = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
            Self {
                index: small(index),
                line: small(line),
                column: small(column),
            }
        }

        /// Offset in the text, in code points.
        pub fn index(self) -> usize {
            self.index as usize
        }

        /// Line, from 1.
        pub fn line(self) -> usize {
            self.line as usize
        }

        /// Column, from 1, in code points.
        pub fn column(self) -> usize {
            self.column as usize
        }

        pub(super) fn from_saphyr(marker: saphyr::Marker) -> Self {
            Self::new(marker.index(), marker.line(), marker.col() + 1)
        }
    }
}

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

    fn from_scan(error: &ScanError) -> Self {
        let kind = if TAB_INDENTATION.contains(&error.info()) {
            LoadErrorKind::TabIndentation
        } else {
            LoadErrorKind::Syntax
        };
        Self::at(kind, error.info(), Mark::from_saphyr(*error.marker()))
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

pub use offsets::{CharOffsets, scalar_end};

/// Byte offsets the parser's marks turn into, proved with Verus (#2612).
mod offsets {
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    #[cfg(verus_keep_ghost)]
    use vstd::utf8::encode_utf8;

    verus! {

    /// Whether byte `b` is a quote that opens a YAML flow scalar.
    pub open spec fn is_quote_byte(b: u8) -> bool {
        b == 34 || b == 39
    }

    /// Whether byte `b` ends a node property (a tag or an anchor).
    pub open spec fn ends_property(b: u8) -> bool {
        b == 32 || b == 9 || b == 13 || b == 10
    }

    /// The end, in bytes, of the scalar written at `start..end` in `source`
    /// (`end` the parser's end mark): for a quoted scalar, just after its
    /// closing quote. The parser's end mark for a quoted scalar runs on over the
    /// blanks and a comment after it on the line, so a span taken from it would
    /// rewrite the comment too. `start` may sit on the scalar's tag or anchor
    /// (`!!str 'x'`, `&a "x"`), which are skipped. A plain or block scalar keeps
    /// `end`.
    ///
    /// Proved (#2612): the result is `end`, or a char boundary after `start`
    /// just after a quote. Every byte it compares is ASCII, so it reads the
    /// UTF-8 bytes and never lands inside a char.
    #[must_use]
    pub fn scalar_end(source: &str, start: usize, end: usize) -> (r: usize)
        ensures
            r == end || (start < r <= opentide_spec::utf8_len(source@) && is_quote_byte(
                encode_utf8(source@)[r - 1],
            ) && opentide_spec::char_boundary(source@, r as nat)),
    {
        let ghost t = source@;
        let bytes = source.as_bytes();
        let n = bytes.len();
        proof {
            opentide_spec::lemma_encode_utf8_len(t);
        }
        let mut at = start;
        // The node's properties (a tag, an anchor, either order), each followed
        // by blanks.
        while at < n && (bytes[at] == b'!' || bytes[at] == b'&')
            invariant
                n == bytes@.len(),
                start <= at,
            decreases n - at,
        {
            let ghost from = at;
            while at < n && !(bytes[at] == b' ' || bytes[at] == b'\t' || bytes[at] == b'\r' || bytes[at]
                == b'\n')
                invariant
                    n == bytes@.len(),
                    from <= at <= n,
                    from < n,
                    !ends_property(bytes@[from as int]),
                decreases n - at,
            {
                at += 1;
            }
            while at < n && (bytes[at] == b' ' || bytes[at] == b'\t')
                invariant
                    n == bytes@.len(),
                    from < at <= n,
                decreases n - at,
            {
                at += 1;
            }
        }
        if at >= n {
            return end;
        }
        let quote = bytes[at];
        if quote != b'"' && quote != b'\'' {
            return end;
        }
        let mut i = at + 1;
        while i < n
            invariant
                t == source@,
                n == bytes@.len(),
                bytes@ == encode_utf8(t),
                n == opentide_spec::utf8_len(t),
                start <= at < i,
                quote == 34 || quote == 39,
            decreases n - i,
        {
            if quote == b'"' && bytes[i] == b'\\' {
                // An escape: the next byte is not the closing quote.
                if i + 1 >= n {
                    return end;
                }
                i += 2;
            } else if bytes[i] == quote {
                if quote == b'\'' && i + 1 < n && bytes[i + 1] == b'\'' {
                    // `''`: a quote inside single quotes.
                    i += 2;
                } else {
                    proof {
                        opentide_spec::lemma_ascii_byte(t, i as int);
                    }
                    return i + 1;
                }
            } else {
                i += 1;
            }
        }
        end
    }

    /// The byte offset of each char of a text, and of its end: a mark's char
    /// index as a byte offset, always on a char boundary.
    pub struct CharOffsets {
        offsets: Vec<usize>,
        #[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = "ghost: the proofs read it"))]
        text: Ghost<Seq<char>>,
    }

    impl CharOffsets {
        /// The text the offsets are of.
        pub closed spec fn text(&self) -> Seq<char> {
            self.text@
        }

        /// Offset `k` is the UTF-8 length of the first `k` chars, for each `k`
        /// up to the text's length.
        #[verifier::type_invariant]
        spec fn inv(&self) -> bool {
            &&& self.offsets@.len() == self.text@.len() + 1
            &&& forall|k: int|
                0 <= k <= self.text@.len() ==> #[trigger] self.offsets@[k] == opentide_spec::utf8_len(
                    self.text@.take(k),
                )
        }

        /// The offsets of `source`'s chars.
        #[must_use]
        #[expect(clippy::while_let_loop, reason = "Verus has no `while let`: the loop carries its invariants")]
        pub fn new(source: &str) -> (r: Self)
            ensures
                r.text() == source@,
        {
            let ghost t = source@;
            let bytes = source.as_bytes();
            let _len = bytes.len();
            let mut offsets: Vec<usize> = Vec::new();
            let mut chars = source.chars();
            let mut at = 0usize;
            let ghost mut i: int = 0;
            proof {
                opentide_spec::lemma_encode_utf8_len(t);
                assert(t.take(0) =~= Seq::<char>::empty());
            }
            loop
                invariant_except_break
                    t == source@,
                    bytes@ == encode_utf8(t),
                    bytes@.len() == opentide_spec::utf8_len(t),
                    _len == bytes@.len(),
                    0 <= i <= t.len(),
                    chars.remaining() == t.skip(i),
                    at == opentide_spec::utf8_len(t.take(i)),
                    offsets@.len() == i,
                    forall|k: int|
                        0 <= k < i ==> #[trigger] offsets@[k] == opentide_spec::utf8_len(t.take(k)),
                ensures
                    t == source@,
                    i == t.len(),
                    at == opentide_spec::utf8_len(t.take(i)),
                    offsets@.len() == i,
                    forall|k: int|
                        0 <= k < i ==> #[trigger] offsets@[k] == opentide_spec::utf8_len(t.take(k)),
                decreases t.len() - i,
            {
                let Some(c) = chars.next() else {
                    break;
                };
                proof {
                    assert(c == t[i]);
                    opentide_spec::lemma_encode_scalar(c);
                    opentide_spec::lemma_prefix_monotonic(t, i + 1, t.len() as int);
                    assert(t.take(t.len() as int) =~= t);
                    assert(t.take(i + 1).drop_last() =~= t.take(i));
                    assert(t.take(i + 1).last() == c);
                    assert(opentide_spec::utf8_len(t.take(i + 1)) == at + opentide_spec::char_utf8_len(c));
                }
                offsets.push(at);
                at += c.len_utf8();
                proof {
                    i = i + 1;
                };
            }
            offsets.push(at);
            CharOffsets { offsets, text: Ghost(t) }
        }

        /// The byte offset of char `index`, or of the text's end past it: the
        /// UTF-8 length of the chars before it, a char boundary.
        #[must_use]
        pub fn byte(&self, index: usize) -> (r: usize)
            ensures
                r == opentide_spec::utf8_len(
                    self.text().take(
                        if index < self.text().len() {
                            index as int
                        } else {
                            self.text().len() as int
                        },
                    ),
                ),
                opentide_spec::char_boundary(self.text(), r as nat),
        {
            proof {
                use_type_invariant(self);
                let t = self.text@;
                opentide_spec::lemma_prefix_boundary(
                    t,
                    if index < t.len() {
                        index as int
                    } else {
                        t.len() as int
                    },
                );
            }
            if index < self.offsets.len() {
                self.offsets[index]
            } else {
                self.offsets[self.offsets.len() - 1]
            }
        }
    }

    } // verus!
}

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

/// A collection being built: its anchor, where it starts, where its children start on the
/// writer's stack, and, for a mapping, the keys so far, each with the line it is first written
/// on, so a repeated key is found in constant time.
#[derive(Debug)]
struct Frame {
    anchor: usize,
    start: Mark,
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
    frames: Vec<Frame>,
    /// Finished anchored nodes, by the parser's anchor id. An anchor is registered only when
    /// its node is finished, so a tree has no cycle.
    anchors: HashMap<usize, u32>,
    documents: usize,
    root: Option<u32>,
    /// The expanded size (nodes, every alias counted in full) of each open
    /// frame's children so far, one per frame.
    sizes: Vec<u64>,
    /// The expanded size of each finished anchored node.
    anchor_sizes: HashMap<usize, u64>,
    /// The expanded size of the root.
    root_size: u64,
    /// The nodes the text writes, an alias counted once.
    written: u64,
    /// The alias that expands to the most nodes, and where it is.
    heaviest_alias: Option<(u64, Mark)>,
    /// Keep every entry of a mapping that repeats a key, instead of failing
    /// with [`LoadErrorKind::DuplicateKey`].
    keep_repeated_keys: bool,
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
/// Untagged, saphyr's [`Scalar`] resolves it (a quoted scalar is a string).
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

/// An untagged plain scalar's value under the core schema, as
/// [`integer::typed`] decides it from saphyr's reading: a core integer is an
/// `i64` or refused (never a rounded float), text that saphyr reads as an
/// integer but the core schema does not write as one (`0x-A`) is a string,
/// and saphyr's null, boolean or float is kept. An empty scalar is `null`.
fn plain_value(text: Cow<'_, str>) -> Result<Parsed<'_>, TagRefusal> {
    if text.is_empty() {
        return Ok(Parsed::Null);
    }
    let core = is_core_integer(&text);
    let read = from_scalar(Scalar::parse_from_cow(Cow::Borrowed(text.as_ref())));
    let kind = match read {
        Parsed::Null => integer::Read::Null,
        Parsed::Bool(_) => integer::Read::Bool,
        Parsed::Int(_) => integer::Read::Int,
        Parsed::Float(_) => integer::Read::Float,
        Parsed::Str(_) => integer::Read::Str,
    };
    match (integer::typed(core, kind), read) {
        (integer::Typed::OutOfRange, _) => Err(TagRefusal::OutOfRange),
        (integer::Typed::Read, Parsed::Null) => Ok(Parsed::Null),
        (integer::Typed::Read, Parsed::Bool(flag)) => Ok(Parsed::Bool(flag)),
        (integer::Typed::Read, Parsed::Int(integer)) => Ok(Parsed::Int(integer)),
        (integer::Typed::Read, Parsed::Float(float)) => Ok(Parsed::Float(float)),
        // `typed` keeps no string of saphyr's: a string is the text itself.
        (integer::Typed::Text | integer::Typed::Read, _) => Ok(Parsed::Str(text)),
    }
}

/// A plain scalar's value under the core schema: saphyr's resolution, except
/// that an integer must be written as the core schema writes one. saphyr
/// parses `0x`/`0o` digits with Rust's `from_str_radix`, which takes a sign
/// after the prefix (`0x-A`, `0o+7`); the core schema does not, so that text
/// is a string. An empty scalar is `null`.
fn resolve_plain(text: Cow<'_, str>) -> Parsed<'_> {
    if text.is_empty() {
        return Parsed::Null;
    }
    if is_core_integer(&text) {
        return from_scalar(Scalar::parse_from_cow(text));
    }
    match from_scalar(Scalar::parse_from_cow(Cow::Borrowed(text.as_ref()))) {
        Parsed::Int(_) | Parsed::Str(_) => Parsed::Str(text),
        Parsed::Null => Parsed::Null,
        Parsed::Bool(flag) => Parsed::Bool(flag),
        Parsed::Float(float) => Parsed::Float(float),
    }
}

/// Whether `text` is an integer of the core schema (`[-+]?[0-9]+`,
/// `0o[0-7]+`, `0x[0-9a-fA-F]+`). saphyr reads one beyond 64 bits as an
/// approximate float, or as a string; the loader refuses it instead.
///
/// Proved (`integer::core_integer`): exactly the grammar of
/// `integer::is_core_integer`, so `0x-A` and `0o+7` are strings.
fn is_core_integer(text: &str) -> bool {
    integer::core_integer(text.as_bytes())
}

/// The core schema's integers, as bytes: the grammar and its proof (#2611).
mod integer {
    use vstd::prelude::*;

    verus! {

    /// A digit of `base` (8, 10 or 16; hex digits in either case).
    pub open spec fn is_digit(base: u8, c: u8) -> bool {
        if base == 8 {
            0x30 <= c <= 0x37
        } else if base == 10 {
            0x30 <= c <= 0x39
        } else {
            (0x30 <= c <= 0x39) || (0x61 <= c <= 0x66) || (0x41 <= c <= 0x46)
        }
    }

    /// One digit of `base` or more, and nothing else.
    pub open spec fn all_digits(base: u8, b: Seq<u8>) -> bool {
        b.len() > 0 && forall|i: int| 0 <= i < b.len() ==> #[trigger] is_digit(base, b[i])
    }

    /// The core schema's integer grammar: `0o[0-7]+`, `0x[0-9a-fA-F]+`, or
    /// `[-+]?[0-9]+` (YAML 1.2.2, 10.3.2). Text that starts `0o` or `0x` is
    /// only ever the octal or hexadecimal form.
    pub open spec fn is_core_integer(b: Seq<u8>) -> bool {
        if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x6F {
            all_digits(8, b.skip(2))
        } else if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x78 {
            all_digits(16, b.skip(2))
        } else if b.len() >= 1 && (b[0] == 0x2D || b[0] == 0x2B) {
            all_digits(10, b.skip(1))
        } else {
            all_digits(10, b)
        }
    }

    /// `0x-A` and `0o+7`, which Rust's `from_str_radix` reads after the
    /// prefix, are not core integers: the loader keeps them as strings.
    pub proof fn lemma_signed_radix_is_text()
        ensures
            !is_core_integer(seq![0x30u8, 0x78, 0x2D, 0x41]),
            !is_core_integer(seq![0x30u8, 0x6F, 0x2B, 0x37]),
    {
        assert(!is_digit(16, 0x2D));
        assert(seq![0x30u8, 0x78, 0x2D, 0x41].skip(2)[0] == 0x2D);
        assert(!is_digit(8, 0x2B));
        assert(seq![0x30u8, 0x6F, 0x2B, 0x37].skip(2)[0] == 0x2B);
    }

    /// [`is_digit`].
    #[expect(clippy::manual_range_contains, reason = "Verus has no specification of `RangeInclusive::contains`")]
    fn digit(base: u8, c: u8) -> (r: bool)
        ensures
            r == is_digit(base, c),
    {
        if base == 8 {
            b'0' <= c && c <= b'7'
        } else if base == 10 {
            b'0' <= c && c <= b'9'
        } else {
            (b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f') || (b'A' <= c && c <= b'F')
        }
    }

    /// [`all_digits`] of `b` from `from`.
    fn digits_from(base: u8, b: &[u8], from: usize) -> (r: bool)
        requires
            from <= b@.len(),
        ensures
            r == all_digits(base, b@.skip(from as int)),
    {
        if from >= b.len() {
            return false;
        }
        let mut i = from;
        while i < b.len()
            invariant
                from <= i <= b@.len(),
                forall|k: int| from <= k < i ==> #[trigger] is_digit(base, b@[k]),
            decreases b.len() - i,
        {
            if !digit(base, b[i]) {
                assert(b@.skip(from as int)[i - from] == b@[i as int]);
                return false;
            }
            i += 1;
        }
        assert forall|k: int| 0 <= k < b@.skip(from as int).len() implies #[trigger] is_digit(
            base,
            b@.skip(from as int)[k],
        ) by {
            assert(b@.skip(from as int)[k] == b@[from + k]);
        }
        true
    }

    /// How saphyr reads a plain scalar: the kind of the value it gives.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Read {
        Null,
        Bool,
        Int,
        Float,
        Str,
    }

    /// What the loader keeps of an untagged plain scalar.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Typed {
        /// saphyr's value.
        Read,
        /// The text, as a string.
        Text,
        /// Refused: a core integer past 64 bits.
        OutOfRange,
    }

    /// What the loader keeps of an untagged plain scalar saphyr reads as
    /// `read`, `core` when its text is a core integer ([`is_core_integer`]).
    ///
    /// Proved: an integer is only ever a core integer's; a core integer is an
    /// integer or refused, never a float or a string; other text keeps saphyr's
    /// null, boolean or float, and is a string otherwise.
    pub(crate) fn typed(core: bool, read: Read) -> (r: Typed)
        ensures
            r == Typed::Read && read == Read::Int ==> core,
            core ==> (r == Typed::Read && read == Read::Int) || r == Typed::OutOfRange,
            !core ==> r != Typed::OutOfRange,
            !core && r == Typed::Read ==> read != Read::Int && read != Read::Str,
            !core && read != Read::Int && read != Read::Str ==> r == Typed::Read,
    {
        match (core, read) {
            (true, Read::Int) => Typed::Read,
            (true, _) => Typed::OutOfRange,
            (false, Read::Int | Read::Str) => Typed::Text,
            (false, Read::Null | Read::Bool | Read::Float) => Typed::Read,
        }
    }

    /// Whether `b` is a core integer ([`is_core_integer`]).
    pub(crate) fn core_integer(b: &[u8]) -> (r: bool)
        ensures
            r == is_core_integer(b@),
    {
        let n = b.len();
        if n >= 2 && b[0] == b'0' && b[1] == b'o' {
            digits_from(8, b, 2)
        } else if n >= 2 && b[0] == b'0' && b[1] == b'x' {
            digits_from(16, b, 2)
        } else if n >= 1 && (b[0] == b'-' || b[0] == b'+') {
            digits_from(10, b, 1)
        } else {
            proof {
                assert(b@.skip(0) =~= b@);
            }
            digits_from(10, b, 0)
        }
    }

    } // verus!
}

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

/// The tab the scanner means when it reports one at `from`: the first tab
/// at or after `from` with only blanks before it on its line, within the
/// next lines. The scanner reports a tab used for indentation where it was
/// reading on the line before (B9: `4:14` for a tab at `5:1`).
fn tab_after(source: &str, from: Mark) -> Option<Mark> {
    let mut line = from.line();
    let mut column = from.column();
    let mut previous = '\0';
    let mut indent = false;
    let mut breaks = 0;
    for (offset, character) in source.chars().skip(from.index()).enumerate() {
        match character {
            '\t' if indent || offset == 0 => {
                return Some(Mark::new(from.index() + offset, line, column));
            }
            // The `\n` of a CRLF: the line was counted at its `\r`.
            '\n' if previous == '\r' => {
                previous = character;
                continue;
            }
            '\n' | '\r' => {
                breaks += 1;
                if breaks > 2 {
                    return None;
                }
                line += 1;
                column = 1;
                indent = true;
                previous = character;
                continue;
            }
            ' ' | '\t' => {}
            _ => indent = false,
        }
        column += 1;
        previous = character;
    }
    None
}

/// The first character YAML 1.2 does not allow in a stream (§5.1: C0
/// controls other than tab and line breaks, DEL, C1 controls other than NEL,
/// U+FFFE and U+FFFF), with its position. saphyr reads them as text.
fn non_printable(source: &str) -> Option<(char, Mark)> {
    let mut line = 1;
    let mut column = 1;
    let mut previous = '\0';
    for (index, character) in source.chars().enumerate() {
        let printable = matches!(character, '\t' | '\n' | '\r' | '\u{85}')
            || ('\u{20}'..='\u{7e}').contains(&character)
            || ('\u{a0}'..='\u{d7ff}').contains(&character)
            || ('\u{e000}'..='\u{fffd}').contains(&character)
            || character >= '\u{10000}';
        if !printable {
            return Some((character, Mark::new(index, line, column)));
        }
        match character {
            // The `\n` of a `\r\n`: the `\r` broke the line already.
            '\n' if previous == '\r' => {}
            '\n' | '\r' => {
                line += 1;
                column = 1;
            }
            _ => column += 1,
        }
        previous = character;
    }
    None
}

impl Builder {
    /// The parser's `error`, placed where a person looks, with what it was
    /// reading (B9): a tab the scanner reports at the end of the line before
    /// it moves onto the tab, and a `[` or `{` still open is named.
    fn scan_error(&self, error: &ScanError, source: &str) -> LoadError {
        let mut found = LoadError::from_scan(error);
        if error.info().contains("tab")
            && let Some(mark) = found.mark
            && let Some(tab) = tab_after(source, mark)
        {
            found.mark = Some(tab);
        }
        let open = self.frames.iter().rev().find_map(|frame| {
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
        if let Some((character, mark)) = non_printable(source) {
            return Err(LoadError::at(
                LoadErrorKind::Syntax,
                format!(
                    "the character U+{:04X} is not allowed in YAML",
                    u32::from(character)
                ),
                mark,
            ));
        }
        // A block scalar that ends the file without a line break: saphyr
        // adds one, which the YAML specification's chomping (§8.1.1.2: the
        // end of the file instead of a final line break) does not.
        // Only when the scalar's last content line is that unterminated last
        // line: after a final line break, or a last line of blanks only (the
        // scalar's trailing indentation), saphyr's line break is the
        // scalar's own.
        let length = source.chars().count();
        let last_line = source.rsplit(['\n', '\r']).next().unwrap_or_default();
        let unterminated_content = !last_line.trim_matches([' ', '\t']).is_empty();
        for event in Parser::new_from_str(source) {
            let (event, span) = event.map_err(|error| self.scan_error(&error, source))?;
            let start = Mark::from_saphyr(span.start);
            let end = Mark::from_saphyr(span.end);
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
                Event::Scalar(text, style, anchor, tag) => {
                    let ends_unterminated = unterminated_content && end.index() == length;
                    self.scalar((text, style, anchor, tag), (start, end), ends_unterminated)?;
                }
                Event::Alias(id) => self.alias(id, start)?,
                Event::SequenceStart(anchor, tag) => {
                    collection_tag_fits(tag.as_ref(), "seq")
                        .map_err(|refusal| refusal.at(start))?;
                    self.open(anchor, start, false)?;
                }
                Event::MappingStart(anchor, tag) => {
                    collection_tag_fits(tag.as_ref(), "map")
                        .map_err(|refusal| refusal.at(start))?;
                    self.open(anchor, start, true)?;
                }
                Event::SequenceEnd | Event::MappingEnd => self.close(end)?,
            }
        }
        let limit = MAX_EXPANDED_NODES.max(self.written.saturating_mul(EXPANSION_FACTOR));
        if self.root_size > limit {
            return Err(LoadError::new(
                LoadErrorKind::AliasExpansion,
                format!(
                    "the aliases expand to more than {limit} nodes; write the repeated \
                     content once, or nest fewer aliases"
                ),
                self.heaviest_alias.map(|(_, mark)| mark),
            ));
        }
        Ok(self.writer.finish(self.root))
    }

    /// A scalar event: its resolved value, the text as written for a plain
    /// number, bool or null, and the chomping fix for an unterminated block
    /// scalar at the end of the file.
    fn scalar(
        &mut self,
        (text, style, anchor, tag): (Cow<'_, str>, ScalarStyle, usize, Option<Cow<'_, Tag>>),
        (start, end): (Mark, Mark),
        ends_unterminated: bool,
    ) -> Result<(), LoadError> {
        // A plain scalar's text is written once: it is the string's own text, or
        // the written text of a null, a boolean or a number.
        let written = if style == ScalarStyle::Plain {
            Some(self.writer.push_text(&text).map_err(|_| too_large(start))?)
        } else {
            None
        };
        let value =
            scalar_value(text, style, tag.as_deref()).map_err(|refusal| refusal.at(start))?;
        let made = match &value {
            Parsed::Str(text) => {
                let mut text: &str = text;
                if matches!(style, ScalarStyle::Literal | ScalarStyle::Folded) && ends_unterminated
                {
                    text = text.strip_suffix('\n').unwrap_or(text);
                }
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
        self.finish(id, start, anchor, 1)
    }

    /// An alias event: the anchored node again, shared, and counted at its
    /// expanded size.
    fn alias(&mut self, id: usize, start: Mark) -> Result<(), LoadError> {
        let Some(&node) = self.anchors.get(&id) else {
            return Err(LoadError::at(
                LoadErrorKind::RecursiveAlias,
                "an alias cannot refer to the node that contains it",
                start,
            ));
        };
        let size = self.anchor_sizes.get(&id).copied().unwrap_or(1);
        if self
            .heaviest_alias
            .is_none_or(|(heaviest, _)| size > heaviest)
        {
            self.heaviest_alias = Some((size, start));
        }
        self.written += 1;
        self.writer.share(node);
        self.attach(node, start, size)
    }

    /// The end of a sequence or a mapping: the collection is written and
    /// finished.
    fn close(&mut self, end: Mark) -> Result<(), LoadError> {
        // The parser pairs every end with its start.
        let Some(frame) = self.frames.pop() else {
            return Ok(());
        };
        let id = self
            .writer
            .close(frame.map.is_some(), frame.base, frame.start, end)
            .map_err(|_| too_large(frame.start))?;
        let children = self.sizes.pop().unwrap_or_default();
        self.finish(id, frame.start, frame.anchor, children.saturating_add(1))
    }

    fn open(&mut self, anchor: usize, start: Mark, map: bool) -> Result<(), LoadError> {
        if self.frames.len() >= MAX_DEPTH {
            return Err(LoadError::at(
                LoadErrorKind::TooDeep,
                format!("collections nest deeper than {MAX_DEPTH} levels"),
                start,
            ));
        }
        self.frames.push(Frame {
            anchor,
            start,
            base: self.writer.begin(),
            map: map.then(HashMap::new),
        });
        self.sizes.push(0);
        Ok(())
    }

    /// Finishes the node `id`, which starts at `start` and whose expanded size is `size`
    /// (itself and its children, every alias in full).
    fn finish(&mut self, id: u32, start: Mark, anchor: usize, size: u64) -> Result<(), LoadError> {
        self.written += 1;
        // Anchor ids start at 1; 0 is no anchor. A later anchor of the same
        // name gets a new id from the parser.
        if anchor > 0 {
            self.anchors.insert(anchor, id);
            self.anchor_sizes.insert(anchor, size);
        }
        self.attach(id, start, size)
    }

    /// Attaches the node `id` to the collection open, or as the root; `start` is where the
    /// text that names it starts (an alias's own position).
    fn attach(&mut self, id: u32, start: Mark, size: u64) -> Result<(), LoadError> {
        match self.sizes.last_mut() {
            Some(total) => *total = total.saturating_add(size),
            None => self.root_size = size,
        }
        let Some(frame) = self.frames.last_mut() else {
            self.root = Some(id);
            return Ok(());
        };
        if let Some(seen) = &mut frame.map
            && self.writer.pending(frame.base).is_multiple_of(2)
        {
            let Some(key) = self.writer.key(id) else {
                return Err(LoadError::at(
                    LoadErrorKind::ComplexKey,
                    "a mapping key must be a scalar, not a sequence or a mapping",
                    start,
                ));
            };
            if !self.keep_repeated_keys {
                match seen.entry(KeyId::of(key)) {
                    std::collections::hash_map::Entry::Occupied(first) => {
                        return Err(LoadError::at(
                            LoadErrorKind::DuplicateKey,
                            format!(
                                "the key '{key}' is repeated (first written on line {})",
                                first.get()
                            ),
                            start,
                        ));
                    }
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(self.writer.start(id).line());
                    }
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
}
