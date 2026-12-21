//! The YAML node tree: the one YAML reader of the workspace. opentide-schema
//! converts a model from it (UC-1.2, #808, re-exported as
//! `opentide_schema::node`), and opentide-analysis reads Tide objects with it
//! (#850). It lives here, at the bottom layer, so that every engine crate,
//! published or not, reads YAML the same way.
//!
//! The text is read as **YAML 1.2** with the core schema, by the saphyr
//! project's crates: [`saphyr_parser`] turns the text into events, each with
//! its span. This module resolves each plain scalar by the core schema (`true`,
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
mod mark {
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;

    /// A position in the document: lines and columns from 1, columns in Unicode
    /// code points, as the CLI prints them.
    ///
    /// Kept as three `u32`s, 12 bytes where `usize`s took 24: every node holds
    /// two, and a workspace holds a hundred thousand nodes (#1071). A document
    /// past 4 Gi code points or lines is far beyond what opentide reads; its
    /// positions there would read as the last one.
    #[verus_verify]
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
    pub struct Mark {
        index: u32,
        line: u32,
        column: u32,
    }

    /// One more, or `u32::MAX` at it.
    #[verus_spec(r =>
        ensures
            r == if n == u32::MAX {
                u32::MAX
            } else {
                (n + 1) as u32
            },
    )]
    fn next_small(n: u32) -> u32 {
        if n == u32::MAX { u32::MAX } else { n + 1 }
    }

    /// The marks of a source, from char indexes alone: its line and column
    /// are counted from the text, never taken from the parser. Reads the text
    /// once while the indexes asked for grow, as the parser's events do, and
    /// from its start again when one goes back.
    #[verus_verify]
    pub(crate) struct Marks<'s> {
        source: &'s str,
        /// The chars after the one at `index`.
        chars: std::str::Chars<'s>,
        /// The char at `index`, `None` at the end.
        next: Option<char>,
        index: usize,
        line: u32,
        column: u32,
        #[cfg(verus_keep_ghost_body)]
        text: Ghost<Seq<char>>,
    }

    #[verus_verify]
    impl<'s> Marks<'s> {
        /// The marks of `source`, from its first char.
        #[expect(
            clippy::needless_as_bytes,
            reason = "Verus specifies `as_bytes`, not `str::len`"
        )]
        #[verus_spec(r => ensures r.wf(), r.text() == source@, r.at() == 0)]
        pub(crate) fn new(source: &'s str) -> Self {
            proof_decl! { let ghost t = source@; }
            proof! {
                opentide_spec::lemma_encode_utf8_len(t);
                opentide_spec::lemma_lengths_bounded(t);
            }
            let _bytes = source.as_bytes().len();
            proof! { assert(t.len() <= _bytes); }
            let mut chars = source.chars();
            let next = chars.next();
            proof! {
                if t.len() > 0 {
                    assert(t.skip(0).skip(1) =~= t.skip(1));
                }
            }
            proof_with! { text: Ghost(t) }
            Marks {
                source,
                chars,
                next,
                index: 0,
                line: 1,
                column: 1,
            }
        }

        /// The mark of char `index`: of the text's end past it. Total.
        #[expect(
            clippy::cast_possible_truncation,
            reason = "checked: at most `u32::MAX` where it is cast"
        )]
        #[verus_spec(r =>
            requires
                old(self).wf(),
            ensures
                final(self).wf(),
                final(self).text() == old(self).text(),
                r.is_at(
                    old(self).text(),
                    if index < old(self).text().len() {
                        index as int
                    } else {
                        old(self).text().len() as int
                    },
                ),
        )]
        pub(crate) fn mark(&mut self, index: usize) -> Mark {
            if index < self.index {
                *self = Marks::new(self.source);
            }
            proof_decl! { let ghost t = self.text@; }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    self.text@ == t,
                    self.index <= index,
                ensures
                    self.wf(),
                    self.text@ == t,
                    self.index == if index < t.len() {
                        index
                    } else {
                        t.len() as usize
                    },
                decreases t.len() - self.index,
            ))]
            while self.index < index {
                let Some(c) = self.next else {
                    break;
                };
                let after = self.chars.next();
                proof_decl! { let ghost k = self.index as int; }
                proof! {
                    if k + 1 < t.len() {
                        assert(t.skip(k + 1).skip(1) =~= t.skip(k + 2));
                        assert(t.skip(k + 1)[0] == t[k + 1]);
                    }
                }
                // A line starts after `c` when it breaks one: `\n`, or a `\r`
                // whose `\n` does not follow.
                let breaks = match after {
                    Some('\n') => c == '\n',
                    _ => c == '\n' || c == '\r',
                };
                if breaks {
                    self.line = next_small(self.line);
                    self.column = 1;
                } else {
                    self.column = next_small(self.column);
                }
                self.index += 1;
                self.next = after;
                proof! {
                    lemma_line_bounds(t, k);
                    assert(is_line_start(t, k + 1) == breaks);
                    assert(self.next == if k + 1 < t.len() {
                        Some(t[k + 1])
                    } else {
                        None
                    });
                    assert(self.index < t.len() ==> self.chars.remaining() == t.skip(self.index + 1));
                    assert(breaks_before(t, k + 1) == breaks_before(t, k) + if breaks {
                        1int
                    } else {
                        0int
                    });
                    assert(self.line == small(1 + breaks_before(t, k + 1)));
                    assert(self.column == small(1 + (k + 1) - last_start(t, k + 1)));
                };
            }
            let index = if self.index > u32::MAX as usize {
                u32::MAX
            } else {
                self.index as u32
            };
            Mark {
                index,
                line: self.line,
                column: self.column,
            }
        }

        /// The mark of the end of the stream (`Mark::is_stream_end`): where
        /// the parser reports what the end of the input closes or breaks.
        #[verus_spec(r =>
            requires
                old(self).wf(),
            ensures
                final(self).wf(),
                final(self).text() == old(self).text(),
                r.is_stream_end(old(self).text()),
        )]
        pub(crate) fn stream_end(&mut self) -> Mark {
            proof_decl! { let ghost t = self.text@; }
            let end = self.mark(usize::MAX);
            proof! {
                lemma_line_bounds(t, t.len() as int);
            }
            if end.column == 1 {
                end
            } else {
                Mark {
                    index: end.index,
                    line: next_small(end.line),
                    column: 1,
                }
            }
        }
    }

    // The contract: what the code above is proved against. Ghost only, erased from a normal build.
    verus! {

    /// `n`, or `u32::MAX` past it: how a mark holds a position.
    pub open spec fn small(n: int) -> u32 {
        if n > u32::MAX {
            u32::MAX
        } else {
            n as u32
        }
    }

    /// Whether a line of `t` starts at char `k`: just after a line break
    /// (`\n`, a `\r` not followed by `\n`, or the `\n` of a `\r\n`), as YAML
    /// breaks lines.
    pub open spec fn is_line_start(t: Seq<char>, k: int) -> bool {
        0 < k <= t.len() && (t[k - 1] == '\n' || (t[k - 1] == '\r' && !(k < t.len() && t[k]
            == '\n')))
    }

    /// How many lines of `t` start at chars `1..=k`.
    pub open spec fn breaks_before(t: Seq<char>, k: int) -> int
        decreases k,
    {
        if k <= 0 {
            0
        } else {
            breaks_before(t, k - 1) + if is_line_start(t, k) {
                1int
            } else {
                0int
            }
        }
    }

    /// Where the line of char `k` of `t` starts.
    pub open spec fn last_start(t: Seq<char>, k: int) -> int
        decreases k,
    {
        if k <= 0 {
            0
        } else if is_line_start(t, k) {
            k
        } else {
            last_start(t, k - 1)
        }
    }

    /// Line counts are not negative, and a line starts at or before its
    /// chars.
    pub proof fn lemma_line_bounds(t: Seq<char>, k: int)
        ensures
            breaks_before(t, k) >= 0,
            k >= 0 ==> 0 <= last_start(t, k) <= k,
        decreases k,
    {
        if k > 0 {
            lemma_line_bounds(t, k - 1);
        }
    }

    impl Mark {
        /// The char index it holds.
        pub closed spec fn index_of(&self) -> u32 {
            self.index
        }

        /// The line it holds.
        pub closed spec fn line_of(&self) -> u32 {
            self.line
        }

        /// The column it holds.
        pub closed spec fn column_of(&self) -> u32 {
            self.column
        }

        /// Whether it is char `k` of `t`: its index, its line (1 and the
        /// lines that start up to it) and its column (1 and the chars since
        /// its line started), each held as `small`.
        pub open spec fn is_at(&self, t: Seq<char>, k: int) -> bool {
            &&& self.index_of() == small(k)
            &&& self.line_of() == small(1 + breaks_before(t, k))
            &&& self.column_of() == small(1 + k - last_start(t, k))
        }

        /// Whether it is the end of the stream `t`. YAML may leave out the
        /// last line break: the end of the stream ends the last line, so
        /// when that line is open (`open_last_line`) the end is where the
        /// line break would put it, at column 1 of the next line; otherwise
        /// it is the text's end (`is_at`).
        pub open spec fn is_stream_end(&self, t: Seq<char>) -> bool {
            if open_last_line(t) {
                &&& self.index_of() == small(t.len() as int)
                &&& self.line_of() == small(2 + breaks_before(t, t.len() as int))
                &&& self.column_of() == 1
            } else {
                self.is_at(t, t.len() as int)
            }
        }
    }

    /// Whether `t` ends inside a line: not empty, and its last char not a
    /// line break.
    pub open spec fn open_last_line(t: Seq<char>) -> bool {
        last_start(t, t.len() as int) < t.len()
    }

    #[expect(clippy::elidable_lifetime_names, reason = "the impl holds only spec functions, erased from the normal build")]
    impl<'s> Marks<'s> {
        /// The text.
        pub(crate) closed spec fn text(&self) -> Seq<char> {
            self.text@
        }

        /// The char the cursor is at.
        pub(crate) closed spec fn at(&self) -> usize {
            self.index
        }

        /// The cursor is at char `index`, with that char's line and column.
        pub(crate) closed spec fn wf(&self) -> bool {
            let t = self.text@;
            &&& t == self.source@
            &&& t.len() <= usize::MAX
            &&& self.index <= t.len()
            &&& self.next == if self.index < t.len() {
                Some(t[self.index as int])
            } else {
                None
            }
            &&& self.index < t.len() ==> self.chars.remaining() == t.skip(self.index + 1)
            &&& self.line == small(1 + breaks_before(t, self.index as int))
            &&& self.column == small(1 + self.index - last_start(t, self.index as int))
        }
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

pub use offsets::{CharOffsets, scalar_end};

/// Byte offsets the parser's marks turn into, proved with Verus (#2612).
mod offsets {
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    #[cfg(verus_keep_ghost)]
    use vstd::utf8::encode_utf8;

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
    #[verus_spec(r =>
        ensures
            r == end || (start < r <= opentide_spec::utf8_len(source@) && is_quote_byte(
                encode_utf8(source@)[r - 1],
            ) && opentide_spec::char_boundary(source@, r as nat)),
    )]
    pub fn scalar_end(source: &str, start: usize, end: usize) -> usize {
        proof_decl! { let ghost t = source@; }
        let bytes = source.as_bytes();
        let n = bytes.len();
        proof! {
            opentide_spec::lemma_encode_utf8_len(t);
        }
        let mut at = start;
        // The node's properties (a tag, an anchor, either order), each followed
        // by blanks.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == bytes@.len(),
                start <= at,
            decreases n - at,
        ))]
        while at < n && (bytes[at] == b'!' || bytes[at] == b'&') {
            proof_decl! { let ghost from = at; }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == bytes@.len(),
                    from <= at <= n,
                    from < n,
                    !ends_property(bytes@[from as int]),
                decreases n - at,
            ))]
            while at < n
                && !(bytes[at] == b' '
                    || bytes[at] == b'\t'
                    || bytes[at] == b'\r'
                    || bytes[at] == b'\n')
            {
                at += 1;
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == bytes@.len(),
                    from < at <= n,
                decreases n - at,
            ))]
            while at < n && (bytes[at] == b' ' || bytes[at] == b'\t') {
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
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                t == source@,
                n == bytes@.len(),
                bytes@ == encode_utf8(t),
                n == opentide_spec::utf8_len(t),
                start <= at < i,
                quote == 34 || quote == 39,
            decreases n - i,
        ))]
        while i < n {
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
                    proof! {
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
    #[verus_verify]
    pub struct CharOffsets {
        offsets: Vec<usize>,
        #[cfg(verus_keep_ghost_body)]
        text: Ghost<Seq<char>>,
    }

    #[verus_verify]
    impl CharOffsets {
        /// The offsets of `source`'s chars.
        #[must_use]
        #[expect(
            clippy::while_let_loop,
            reason = "Verus has no `while let`: the loop carries its invariants"
        )]
        #[verus_spec(r => ensures r.text() == source@)]
        pub fn new(source: &str) -> Self {
            proof_decl! { let ghost t = source@; }
            let bytes = source.as_bytes();
            let _len = bytes.len();
            let mut offsets: Vec<usize> = Vec::new();
            let mut chars = source.chars();
            let mut at = 0usize;
            proof_decl! { let ghost mut i: int = 0; }
            proof! {
                opentide_spec::lemma_encode_utf8_len(t);
                assert(t.take(0) =~= Seq::<char>::empty());
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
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
            ))]
            loop {
                let Some(c) = chars.next() else {
                    break;
                };
                proof! {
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
                proof! {
                    i = i + 1;
                };
            }
            offsets.push(at);
            proof_with! { text: Ghost(t) }
            CharOffsets { offsets }
        }

        /// The byte offset of char `index`, or of the text's end past it: the
        /// UTF-8 length of the chars before it, a char boundary.
        #[must_use]
        #[verus_spec(r =>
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
        )]
        pub fn byte(&self, index: usize) -> usize {
            proof! {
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

    // The contract: what the code above is proved against. Ghost only, erased from a normal build.
    verus! {

    /// Whether byte `b` is a quote that opens a YAML flow scalar.
    pub open spec fn is_quote_byte(b: u8) -> bool {
        b == 34 || b == 39
    }

    /// Whether byte `b` ends a node property (a tag or an anchor).
    pub open spec fn ends_property(b: u8) -> bool {
        b == 32 || b == 9 || b == 13 || b == 10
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

/// A collection being built: where it starts, where its children start on the writer's
/// stack, and, for a mapping, the keys so far, each with the line it is first written on, so a
/// repeated key is found in constant time. Its anchor and sizes are in [`Accounts`].
#[derive(Debug, Default)]
struct Frame {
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
    /// The collections open, the anchors finished, and the nodes written and
    /// expanded (#2611). An anchor is registered only when its node is
    /// finished, so a tree has no cycle.
    accounts: Accounts<Frame>,
    documents: usize,
    root: Option<u32>,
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
mod core_schema {
    use vstd::prelude::*;

    /// The type the core schema gives a plain scalar.
    #[verus_verify]
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Class {
        Null,
        Bool(bool),
        /// A core integer that fits 64 bits.
        Int(i64),
        /// A core integer past 64 bits.
        OutOfRange,
        Float,
        Str,
    }

    /// `b` is the four bytes `w0 w1 w2 w3`.
    #[verus_spec(r => ensures r == (b@ == seq![w0, w1, w2, w3]))]
    fn word4(b: &[u8], w0: u8, w1: u8, w2: u8, w3: u8) -> bool {
        let r = b.len() == 4 && b[0] == w0 && b[1] == w1 && b[2] == w2 && b[3] == w3;
        proof! {
            if r {
                assert(b@ =~= seq![w0, w1, w2, w3]);
            }
            if b@ == seq![w0, w1, w2, w3] {
                assert(b@[3] == w3);
            }
        }
        r
    }

    /// `b` is the five bytes `w0 w1 w2 w3 w4`.
    #[verus_spec(r => ensures r == (b@ == seq![w0, w1, w2, w3, w4]))]
    fn word5(b: &[u8], w0: u8, w1: u8, w2: u8, w3: u8, w4: u8) -> bool {
        let r = b.len() == 5 && b[0] == w0 && b[1] == w1 && b[2] == w2 && b[3] == w3 && b[4] == w4;
        proof! {
            if r {
                assert(b@ =~= seq![w0, w1, w2, w3, w4]);
            }
            if b@ == seq![w0, w1, w2, w3, w4] {
                assert(b@[4] == w4);
            }
        }
        r
    }

    /// `is_digit`.
    #[expect(
        clippy::manual_range_contains,
        reason = "Verus has no specification of `RangeInclusive::contains`"
    )]
    #[verus_spec(r => ensures r == is_digit(base, c))]
    fn digit(base: u8, c: u8) -> bool {
        if base == 8 {
            b'0' <= c && c <= b'7'
        } else if base == 10 {
            b'0' <= c && c <= b'9'
        } else {
            (b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f') || (b'A' <= c && c <= b'F')
        }
    }

    /// `digit_value`.
    #[verus_spec(r => requires is_digit(16, c), ensures r == digit_value(c))]
    fn digit_of(c: u8) -> u8 {
        if c <= b'9' {
            c - b'0'
        } else if c >= b'a' {
            c - b'a' + 10
        } else {
            c - b'A' + 10
        }
    }

    /// What the digits of a core integer give.
    #[verus_verify]
    enum Digits {
        /// Not one digit of the base or more.
        Not,
        /// Digits whose value passes the limit.
        Over,
        /// Digits, and their value.
        Value(u64),
    }

    /// The digits of `base` that `b` holds from `from`, and their value up
    /// to `limit`, in one pass.
    #[verus_spec(r =>
        requires
            from <= b@.len(),
            base == 8 || base == 10 || base == 16,
            limit <= 0x8000_0000_0000_0000u64,
        ensures
            (r is Not) == !all_digits(base, b@.skip(from as int)),
            r is Over ==> value(base as int, b@.skip(from as int)) > limit,
            r matches Digits::Value(v) ==> v == value(base as int, b@.skip(from as int)) && v
                <= limit,
    )]
    fn digits(base: u8, b: &[u8], from: usize, limit: u64) -> Digits {
        let len = b.len();
        if from >= len {
            return Digits::Not;
        }
        let mut acc: u64 = 0;
        let mut over = false;
        let mut at = from;
        proof! {
            assert(b@.subrange(from as int, from as int) =~= Seq::<u8>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= at <= len,
                len == b@.len(),
                acc <= limit,
                limit <= 0x8000_0000_0000_0000u64,
                base == 8 || base == 10 || base == 16,
                forall|k: int| from <= k < at ==> #[trigger] is_digit(base, b@[k]),
                !over ==> acc == value(base as int, b@.subrange(from as int, at as int)),
                over ==> value(base as int, b@.subrange(from as int, at as int)) > limit,
            decreases len - at,
        ))]
        while at < len {
            let byte = b[at];
            if !digit(base, byte) {
                proof! { assert(b@.skip(from as int)[at - from] == b@[at as int]); }
                return Digits::Not;
            }
            let unit = digit_of(byte);
            proof_decl! { let ghost before = value(base as int, b@.subrange(from as int, at as int)); }
            proof! {
                let s = b@.subrange(from as int, at + 1);
                assert(s.drop_last() =~= b@.subrange(from as int, at as int));
                assert(s.last() == byte);
                assert(value(base as int, s) == before * base + unit);
            }
            if over {
                proof! {
                    assert(before * base + unit > limit) by (nonlinear_arith)
                        requires
                            before > limit,
                            limit >= 0,
                            base >= 1,
                            unit >= 0,
                    ;
                };
            } else {
                let scale = u64::from(base);
                if acc > limit / scale {
                    proof! {
                        assert(acc * scale > limit) by (nonlinear_arith)
                            requires
                                acc > limit / scale,
                                scale > 0,
                                limit >= 0,
                        ;
                    }
                    over = true;
                } else {
                    proof! {
                        assert(acc * scale <= limit) by (nonlinear_arith)
                            requires
                                acc <= limit / scale,
                                scale > 0,
                                limit >= 0,
                        ;
                    }
                    let next = acc * scale + u64::from(unit);
                    if next > limit {
                        over = true;
                    } else {
                        acc = next;
                    }
                }
            }
            at += 1;
        }
        proof! {
            assert(b@.subrange(from as int, len as int) =~= b@.skip(from as int));
            assert forall|k: int| 0 <= k < b@.skip(from as int).len() implies #[trigger] is_digit(
                base,
                b@.skip(from as int)[k],
            ) by {
                assert(b@.skip(from as int)[k] == b@[from + k]);
            }
        }
        if over {
            Digits::Over
        } else {
            Digits::Value(acc)
        }
    }

    /// `b`'s class if it is a core integer (`is_core_integer`).
    #[expect(
        clippy::cast_possible_wrap,
        reason = "proved: `v` is at most `i64::MAX` where it is cast"
    )]
    #[verus_spec(r =>
        ensures
            r is None == !is_core_integer(b@),
            r matches Some(c) ==> c == int_class(b@),
    )]
    fn integer(b: &[u8]) -> Option<Class> {
        let n = b.len();
        let (base, from, negative) = if n >= 2 && b[0] == b'0' && b[1] == b'o' {
            (8u8, 2usize, false)
        } else if n >= 2 && b[0] == b'0' && b[1] == b'x' {
            (16, 2, false)
        } else if n >= 1 && b[0] == b'-' {
            (10, 1, true)
        } else if n >= 1 && b[0] == b'+' {
            (10, 1, false)
        } else {
            proof! {
                assert(b@.skip(0) =~= b@);
            }
            (10, 0, false)
        };
        let limit = if negative {
            0x8000_0000_0000_0000u64
        } else {
            0x7FFF_FFFF_FFFF_FFFFu64
        };
        match digits(base, b, from, limit) {
            Digits::Not => None,
            Digits::Over => Some(Class::OutOfRange),
            Digits::Value(v) => {
                if !negative {
                    Some(Class::Int(v as i64))
                } else if v == limit {
                    Some(Class::Int(i64::MIN))
                } else {
                    Some(Class::Int(-(v as i64)))
                }
            }
        }
    }

    /// How many decimal digits `b` holds from `i` (`run`).
    #[verus_spec(r =>
        requires
            i <= b@.len(),
        ensures
            r == run(b@, i as int),
            i + r <= b@.len(),
    )]
    fn run_from(b: &[u8], i: usize) -> usize {
        let mut j = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j <= b@.len(),
                run(b@, i as int) == (j - i) + run(b@, j as int),
            decreases b.len() - j,
        ))]
        while j < b.len() {
            if !digit(10, b[j]) {
                return j - i;
            }
            j += 1;
        }
        j - i
    }

    /// Whether `b`, from `i`, is `([eE][-+]?[0-9]+)?` and nothing more
    /// (`exponent_ends`).
    #[verus_spec(r => requires i <= b@.len(), ensures r == exponent_ends(b@, i as int))]
    fn exponent(b: &[u8], i: usize) -> bool {
        let n = b.len();
        if i == n {
            return true;
        }
        if b[i] != b'e' && b[i] != b'E' {
            return false;
        }
        let j = if i + 1 < n && (b[i + 1] == b'+' || b[i + 1] == b'-') {
            i + 2
        } else {
            i + 1
        };
        let digits = run_from(b, j);
        digits > 0 && j + digits == n
    }

    /// Whether `b` is a core float (`is_core_float`).
    #[expect(
        clippy::bool_to_int_with_if,
        reason = "Verus has no specification of `usize::from(bool)`"
    )]
    #[verus_spec(r => ensures r == is_core_float(b@))]
    fn core_float(b: &[u8]) -> bool {
        let len = b.len();
        if len == 4
            && (word4(b, b'.', b'i', b'n', b'f')
                || word4(b, b'.', b'I', b'n', b'f')
                || word4(b, b'.', b'I', b'N', b'F')
                || word4(b, b'.', b'n', b'a', b'n')
                || word4(b, b'.', b'N', b'a', b'N')
                || word4(b, b'.', b'N', b'A', b'N'))
        {
            return true;
        }
        if len == 5 && (b[0] == b'+' || b[0] == b'-') {
            let tail = b.split_at(1).1;
            proof! {
                assert(tail@ =~= b@.skip(1));
            }
            if word4(tail, b'.', b'i', b'n', b'f')
                || word4(tail, b'.', b'I', b'n', b'f')
                || word4(tail, b'.', b'I', b'N', b'F')
            {
                return true;
            }
        }
        proof! {
            if is_sign(b@, 0) && is_inf(b@.skip(1)) {
                assert(b@.skip(1).len() == 4);
                assert(len == 5);
            }
            assert(!is_float_word(b@));
        }
        let sign: usize = if len > 0 && (b[0] == b'+' || b[0] == b'-') {
            1
        } else {
            0
        };
        let whole = run_from(b, sign);
        let point = sign + whole;
        if point < len && b[point] == b'.' {
            let fraction = run_from(b, point + 1);
            whole + fraction > 0 && exponent(b, point + 1 + fraction)
        } else {
            whole > 0 && exponent(b, point)
        }
    }

    /// The class of the plain scalar `b` (`class`).
    #[verus_spec(r => ensures r == class(b@))]
    fn classify(b: &[u8]) -> Class {
        let n = b.len();
        let null = n == 0
            || (n == 1 && b[0] == b'~')
            || (n == 4
                && (word4(b, b'n', b'u', b'l', b'l')
                    || word4(b, b'N', b'u', b'l', b'l')
                    || word4(b, b'N', b'U', b'L', b'L')));
        proof! {
            if n == 1 && b[0] == b'~' {
                assert(b@ =~= seq![b'~']);
            }
            if b@ == seq![b'~'] {
                assert(b@[0] == b'~');
            }
        }
        if null {
            return Class::Null;
        }
        if n == 4
            && (word4(b, b't', b'r', b'u', b'e')
                || word4(b, b'T', b'r', b'u', b'e')
                || word4(b, b'T', b'R', b'U', b'E'))
        {
            return Class::Bool(true);
        }
        if n == 5
            && (word5(b, b'f', b'a', b'l', b's', b'e')
                || word5(b, b'F', b'a', b'l', b's', b'e')
                || word5(b, b'F', b'A', b'L', b'S', b'E'))
        {
            return Class::Bool(false);
        }
        if let Some(class) = integer(b) {
            return class;
        }
        if core_float(b) {
            Class::Float
        } else {
            Class::Str
        }
    }

    /// The value of a core float, read by saphyr's `parse_core_schema_fp`
    /// (Rust's `f64` parser, and the named infinities and NaN). Trusted: it
    /// reads every text of the core schema's float grammar.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures is_core_float(b@) ==> r is Some)]
    pub(crate) fn float_of(b: &[u8]) -> Option<f64> {
        core::str::from_utf8(b)
            .ok()
            .and_then(saphyr::parse_core_schema_fp)
    }

    /// A plain scalar's value under the core schema.
    #[verus_verify]
    #[derive(Debug, Clone, Copy, PartialEq)]
    pub(crate) enum Resolved {
        Null,
        Bool(bool),
        Int(i64),
        /// A core integer past 64 bits.
        OutOfRange,
        Float(f64),
        /// The text itself.
        Str,
    }

    /// The plain scalar `b`'s value under the core schema.
    ///
    /// Proved: the type taken is exactly the core schema's (`class`): null,
    /// boolean and integer values are the ones the text writes, an integer
    /// past 64 bits is refused rather than rounded, and only a core float is
    /// a float.
    #[verus_spec(r =>
        ensures
            match class(b@) {
                Class::Null => r == Resolved::Null,
                Class::Bool(flag) => r == Resolved::Bool(flag),
                Class::Int(integer) => r == Resolved::Int(integer),
                Class::OutOfRange => r == Resolved::OutOfRange,
                Class::Float => r is Float,
                Class::Str => r == Resolved::Str,
            },
    )]
    pub(crate) fn resolve(b: &[u8]) -> Resolved {
        match classify(b) {
            Class::Null => Resolved::Null,
            Class::Bool(flag) => Resolved::Bool(flag),
            Class::Int(integer) => Resolved::Int(integer),
            Class::OutOfRange => Resolved::OutOfRange,
            Class::Float => match float_of(b) {
                Some(float) => Resolved::Float(float),
                None => Resolved::Str,
            },
            Class::Str => Resolved::Str,
        }
    }

    // The contract: what the code above is proved against. Ghost only, erased from a normal build.
    verus! {

    /// A digit of `base` (8, 10 or 16; hex digits in either case).
    pub(crate) open spec fn is_digit(base: u8, c: u8) -> bool {
        if base == 8 {
            0x30 <= c <= 0x37
        } else if base == 10 {
            0x30 <= c <= 0x39
        } else {
            (0x30 <= c <= 0x39) || (0x61 <= c <= 0x66) || (0x41 <= c <= 0x46)
        }
    }

    /// One digit of `base` or more, and nothing else.
    pub(crate) open spec fn all_digits(base: u8, b: Seq<u8>) -> bool {
        b.len() > 0 && forall|i: int| 0 <= i < b.len() ==> #[trigger] is_digit(base, b[i])
    }

    /// `null | Null | NULL | ~`, or no text at all.
    pub(crate) open spec fn is_null(b: Seq<u8>) -> bool {
        b.len() == 0 || b == seq![b'~'] || b == seq![b'n', b'u', b'l', b'l'] || b == seq![
            b'N',
            b'u',
            b'l',
            b'l',
        ] || b == seq![b'N', b'U', b'L', b'L']
    }

    /// `true | True | TRUE`.
    pub(crate) open spec fn is_true(b: Seq<u8>) -> bool {
        b == seq![b't', b'r', b'u', b'e'] || b == seq![b'T', b'r', b'u', b'e'] || b == seq![
            b'T',
            b'R',
            b'U',
            b'E',
        ]
    }

    /// `false | False | FALSE`.
    pub(crate) open spec fn is_false(b: Seq<u8>) -> bool {
        b == seq![b'f', b'a', b'l', b's', b'e'] || b == seq![b'F', b'a', b'l', b's', b'e'] || b
            == seq![b'F', b'A', b'L', b'S', b'E']
    }

    /// The core schema's integer grammar: `0o[0-7]+`, `0x[0-9a-fA-F]+`, or
    /// `[-+]?[0-9]+`. Text that starts `0o` or `0x` is only ever the octal or
    /// hexadecimal form.
    pub(crate) open spec fn is_core_integer(b: Seq<u8>) -> bool {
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

    /// The value of a digit of base 8, 10 or 16.
    pub(crate) open spec fn digit_value(c: u8) -> int {
        if 0x30 <= c <= 0x39 {
            c - 0x30
        } else if 0x61 <= c <= 0x66 {
            c - 0x61 + 10
        } else {
            c - 0x41 + 10
        }
    }

    /// The number the digits `b` write in `base`, most significant first.
    pub(crate) open spec fn value(base: int, b: Seq<u8>) -> int
        decreases b.len(),
    {
        if b.len() == 0 {
            0
        } else {
            value(base, b.drop_last()) * base + digit_value(b.last())
        }
    }

    /// The integer a core integer writes.
    pub(crate) open spec fn integer_value(b: Seq<u8>) -> int {
        if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x6F {
            value(8, b.skip(2))
        } else if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x78 {
            value(16, b.skip(2))
        } else if b.len() >= 1 && b[0] == 0x2D {
            -value(10, b.skip(1))
        } else if b.len() >= 1 && b[0] == 0x2B {
            value(10, b.skip(1))
        } else {
            value(10, b)
        }
    }

    /// How many decimal digits start at `i`.
    pub(crate) open spec fn run(b: Seq<u8>, i: int) -> int
        decreases b.len() - i,
    {
        if 0 <= i < b.len() && is_digit(10, b[i]) {
            1 + run(b, i + 1)
        } else {
            0
        }
    }

    /// Whether `b` is `+` or `-` at `i`.
    pub(crate) open spec fn is_sign(b: Seq<u8>, i: int) -> bool {
        0 <= i < b.len() && (b[i] == 0x2B || b[i] == 0x2D)
    }

    /// From `i`, `([eE][-+]?[0-9]+)?` and the end of the text.
    pub(crate) open spec fn exponent_ends(b: Seq<u8>, i: int) -> bool {
        i == b.len() || (0 <= i < b.len() && (b[i] == 0x65 || b[i] == 0x45) && {
            let j = if is_sign(b, i + 1) {
                i + 2
            } else {
                i + 1
            };
            run(b, j) > 0 && j + run(b, j) == b.len()
        })
    }

    /// `[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?`, each run of
    /// digits read whole.
    pub(crate) open spec fn is_float_number(b: Seq<u8>) -> bool {
        let s = if is_sign(b, 0) {
            1int
        } else {
            0int
        };
        let a = run(b, s);
        let p = s + a;
        if p < b.len() && b[p] == 0x2E {
            let f = run(b, p + 1);
            a + f > 0 && exponent_ends(b, p + 1 + f)
        } else {
            a > 0 && exponent_ends(b, p)
        }
    }

    /// `.inf | .Inf | .INF`.
    pub(crate) open spec fn is_inf(b: Seq<u8>) -> bool {
        b == seq![b'.', b'i', b'n', b'f'] || b == seq![b'.', b'I', b'n', b'f'] || b == seq![
            b'.',
            b'I',
            b'N',
            b'F',
        ]
    }

    /// `[-+]?\.(inf|Inf|INF)` or `\.(nan|NaN|NAN)`.
    pub(crate) open spec fn is_float_word(b: Seq<u8>) -> bool {
        is_inf(b) || (is_sign(b, 0) && is_inf(b.skip(1))) || b == seq![b'.', b'n', b'a', b'n']
            || b == seq![b'.', b'N', b'a', b'N'] || b == seq![b'.', b'N', b'A', b'N']
    }

    /// The core schema's float grammar.
    pub(crate) open spec fn is_core_float(b: Seq<u8>) -> bool {
        is_float_word(b) || is_float_number(b)
    }

    /// The core integer `b`'s class.
    pub(crate) open spec fn int_class(b: Seq<u8>) -> Class {
        let v = integer_value(b);
        if i64::MIN <= v <= i64::MAX {
            Class::Int(v as i64)
        } else {
            Class::OutOfRange
        }
    }

    /// The core schema's resolution of a plain scalar (10.3.2): null, then
    /// boolean, integer and float, and a string otherwise.
    pub(crate) open spec fn class(b: Seq<u8>) -> Class {
        if is_null(b) {
            Class::Null
        } else if is_true(b) {
            Class::Bool(true)
        } else if is_false(b) {
            Class::Bool(false)
        } else if is_core_integer(b) {
            int_class(b)
        } else if is_core_float(b) {
            Class::Float
        } else {
            Class::Str
        }
    }

    /// `0x-A` and `0o+7`, which Rust's `from_str_radix` reads after the
    /// prefix, are not core integers, nor core floats: the loader keeps them
    /// as strings.
    pub(crate) proof fn lemma_signed_radix_is_text()
        ensures
            class(seq![b'0', b'x', b'-', b'A']) == Class::Str,
            class(seq![b'0', b'o', b'+', b'7']) == Class::Str,
    {
        let hex = seq![b'0', b'x', b'-', b'A'];
        let oct = seq![b'0', b'o', b'+', b'7'];
        assert(hex[0] == b'0' && hex[1] == b'x' && hex.skip(2)[0] == b'-');
        assert(!is_digit(16, hex.skip(2)[0]));
        assert(!all_digits(16, hex.skip(2)));
        assert(oct[0] == b'0' && oct[1] == b'o' && oct.skip(2)[0] == b'+');
        assert(!is_digit(8, oct.skip(2)[0]));
        assert(!all_digits(8, oct.skip(2)));
        assert(!is_inf(hex.skip(1)) && !is_inf(oct.skip(1)));
        assert(run(hex, 0) == 1 + run(hex, 1));
        assert(run(oct, 0) == 1 + run(oct, 1));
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
            // What the end of the input closes (a block collection, the
            // document, the stream) is at the end of the stream; everything
            // the parser read is where it is in the text.
            let closed_by_the_end = span.start.index() == span.end.index()
                && span.end.index() >= length
                && matches!(
                    event,
                    Event::SequenceEnd | Event::MappingEnd | Event::DocumentEnd | Event::StreamEnd
                );
            let (start, end) = if closed_by_the_end {
                let end = marks.stream_end();
                (end, end)
            } else {
                (marks.mark(span.start.index()), marks.mark(span.end.index()))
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
        Ok(tree)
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

    fn open(&mut self, anchor: usize, start: Mark, map: bool) -> Result<(), LoadError> {
        let frame = Frame {
            start,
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
