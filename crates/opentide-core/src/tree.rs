//! The YAML node tree: one arena per document, read and built through handles (ADR 0019,
//! #1595).
//!
//! A tree holds three buffers and no pointers to its own nodes: one 40-byte record per node,
//! the children of every collection (a sequence's items, then a mapping's key and value
//! alternating, so a collection is one contiguous slice), and one string buffer for every string
//! scalar and written text. A document is therefore a handful of allocations however many nodes
//! it holds, and freeing it is close to free (#1071).
//!
//! [`Node`] is a `Copy` borrowed handle on one node; [`NodeRef`] is an owning one, for code that
//! keeps a subtree past the call that found it (the workspace index, the Tide objects, `Any`): it
//! pins the whole document. [`Builder`] is the one way to make a tree by hand (the TOML reader,
//! the models' `Any`, migrations, tests); the YAML loader writes the same arena
//! ([`crate::node::load`]).
//!
//! An alias reuses its anchor's node, so a tree is a DAG and a tree of aliases costs one node per
//! anchor. Trees are immutable: a changed tree is a new tree, made with [`Builder::graft`] for
//! what it keeps.

use std::fmt;
use std::sync::Arc;

use vstd::prelude::*;

use crate::node::Mark;
use crate::node::scalar::Form;

mod arena;
mod draft;
mod handle;

pub(crate) use arena::{BOOL, FLOAT, INT, KIND_MASK, MAP, NULL, Overflow, SEQ, Writer};
use arena::{Bits, DATETIME, NodeId, STR};
use draft::Draft;
pub(crate) use handle::Tree;
pub use handle::{Entries, EntriesIter, Entry, Items, ItemsIter, Node, NodeRef};

impl Default for Tree {
    fn default() -> Self {
        Self::new(arena::Nodes::default(), None)
    }
}

impl Tree {
    /// Sets the source and its line tables.
    pub(crate) fn set_source(&mut self, source: String) {
        self.lines = crate::node::split_lines(&source);
        self.line_chars = std::iter::repeat_with(crate::node::LineCell::default)
            .take(self.lines.len())
            .collect();
        self.source = source;
    }

    /// How many nodes the tree holds.
    #[cfg(test)]
    fn node_count(&self) -> usize {
        self.nodes().len()
    }

    /// The bytes the node buffers hold.
    #[cfg(test)]
    fn capacity_bytes(&self) -> usize {
        self.nodes().capacity_bytes()
    }
}

/// A scalar for [`Builder::scalar`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Scalar<'a> {
    /// `null`.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// An integer.
    Int(i64),
    /// A floating-point number.
    Float(f64),
    /// A string.
    Str(&'a str),
    /// A TOML date-time, as written.
    Datetime(&'a str),
}

/// A scalar as a record holds it: bits, or a text (a date-time's when `true`).
enum Held<'a> {
    Bits(Bits),
    Text(&'a str, bool),
}

impl<'a> Held<'a> {
    fn of(scalar: Scalar<'a>) -> Self {
        Self::Bits(match scalar {
            Scalar::Null => Bits::Null,
            Scalar::Bool(flag) => Bits::Bool(flag),
            Scalar::Int(integer) => Bits::Int(u64::from_ne_bytes(integer.to_ne_bytes())),
            Scalar::Float(float) => Bits::Float(float.to_bits()),
            Scalar::Str(text) => return Self::Text(text, false),
            Scalar::Datetime(text) => return Self::Text(text, true),
        })
    }
}

/// What the writer's records hold of a node, read back while a tree is written and when one is
/// copied. Its methods that write are proved ([`arena`]); these read and combine them.
impl Writer {
    /// A scalar node, with its written text (a range [`Writer::push_text`] returned).
    pub(crate) fn scalar(
        &mut self,
        scalar: Scalar<'_>,
        start: Mark,
        end: Mark,
        written: Option<(u32, u32)>,
    ) -> Result<NodeId, Overflow> {
        match Held::of(scalar) {
            Held::Bits(bits) => self.bits(bits, start, end, written),
            Held::Text(text, datetime) => {
                let range = self.push_text(text)?;
                self.text_node(datetime, range, start, end, written)
            }
        }
    }

    /// The value of the scalar `id`, while the tree is written: what a key is compared by.
    pub(crate) fn key(&self, id: NodeId) -> Option<KeyRef<'_>> {
        let rec = self.rec(id);
        Some(match rec.meta & KIND_MASK {
            NULL => KeyRef::Null,
            BOOL => KeyRef::Bool(rec.payload != 0),
            INT => KeyRef::Int(i64::from_ne_bytes(rec.payload.to_ne_bytes())),
            FLOAT => KeyRef::Float(rec.payload),
            STR => KeyRef::Str(self.str_of(id)),
            _ => return None,
        })
    }

    /// Where the node `id` starts.
    pub(crate) fn start(&self, id: NodeId) -> Mark {
        self.rec(id).start
    }

    /// The tree, its buffers cut to what they hold; its expansion bound is the records written,
    /// every one of which the arena keeps.
    pub(crate) fn finish(self, root: Option<NodeId>) -> Tree {
        Tree::new(self.into_nodes(), root)
    }
}

/// A scalar key's identity while a tree is written: two keys are the same key when they are the
/// same type and value (floats by their bits, so `.nan` equals itself).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum KeyRef<'a> {
    Null,
    Bool(bool),
    Int(i64),
    Float(u64),
    Str(&'a str),
}

/// A key as YAML 1.2 writes it, as [`Value`]'s `Display` does.
impl fmt::Display for KeyRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Null => Value::Null.fmt(f),
            Self::Bool(flag) => Value::Bool(flag).fmt(f),
            Self::Int(integer) => Value::Int(integer).fmt(f),
            Self::Float(bits) => Value::Float(f64::from_bits(bits)).fmt(f),
            Self::Str(text) => f.write_str(text),
        }
    }
}

/// The tree with no node, which empty [`Items`] and [`Entries`] point at.
fn empty_tree() -> &'static Arc<Tree> {
    static EMPTY: std::sync::LazyLock<Arc<Tree>> =
        std::sync::LazyLock::new(|| Arc::new(Tree::default()));
    &EMPTY
}

/// What a node holds, borrowed from its tree.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value<'a> {
    /// `null`, `~` or nothing.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// An integer that fits in 64 bits.
    Int(i64),
    /// A floating-point number, `.inf` and `.nan` included.
    Float(f64),
    /// A string: quoted, or plain text no other type takes (dates included).
    Str(&'a str),
    /// A TOML offset date-time, local date-time, local date or local time, as written
    /// (`1979-05-27T07:32:00Z`). YAML 1.2's core schema has no such type, so only a configuration
    /// file holds one; a field that takes a string does not take it.
    Datetime(&'a str),
    /// A sequence.
    Seq(Items<'a>),
    /// A mapping, in the document's order, keys unique.
    Map(Entries<'a>),
}

impl Value<'_> {
    /// The type's name in messages: `null`, `boolean`, `integer`, `float`, `string`, `datetime`,
    /// `sequence`, `mapping`.
    pub fn type_name(&self) -> &'static str {
        match self {
            Self::Null => "null",
            Self::Bool(_) => "boolean",
            Self::Int(_) => "integer",
            Self::Float(_) => "float",
            Self::Str(_) => "string",
            Self::Datetime(_) => "datetime",
            Self::Seq(_) => "sequence",
            Self::Map(_) => "mapping",
        }
    }
}

/// A scalar as YAML 1.2 writes it (`null`, `true`, `12`, `1.5`, `.inf`, the text); a collection
/// as `[...]` or `{...}`. A field path holds a key that is not a string this way.
impl fmt::Display for Value<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Null => f.write_str("null"),
            Self::Bool(flag) => write!(f, "{flag}"),
            Self::Int(integer) => write!(f, "{integer}"),
            Self::Float(float) if float.is_nan() => f.write_str(".nan"),
            Self::Float(float) if float.is_infinite() => {
                f.write_str(if *float > 0.0 { ".inf" } else { "-.inf" })
            }
            Self::Float(float) => write!(f, "{float:?}"),
            Self::Str(text) | Self::Datetime(text) => f.write_str(text),
            Self::Seq(_) => f.write_str("[...]"),
            Self::Map(_) => f.write_str("{...}"),
        }
    }
}

impl<'a> Node<'a> {
    /// What the node holds.
    #[must_use]
    pub fn value(self) -> Value<'a> {
        let rec = self.rec();
        match rec.meta & KIND_MASK {
            BOOL => Value::Bool(rec.payload != 0),
            INT => Value::Int(i64::from_ne_bytes(rec.payload.to_ne_bytes())),
            FLOAT => Value::Float(f64::from_bits(rec.payload)),
            STR => Value::Str(self.string().unwrap_or_default()),
            DATETIME => Value::Datetime(self.string().unwrap_or_default()),
            SEQ => Value::Seq(self.items().unwrap_or_default()),
            MAP => Value::Map(self.entries().unwrap_or_default()),
            _ => Value::Null,
        }
    }

    /// Where the node starts (its anchor or tag, when it has one).
    #[must_use]
    pub fn start(self) -> Mark {
        self.rec().start
    }

    /// Where it ends: just after a scalar; at the token after a block collection.
    #[must_use]
    pub fn end(self) -> Mark {
        self.rec().end
    }

    /// How the scalar is written, for [`crate::node::scalar::read`] to read it in place as the
    /// loader did, also when the node is an alias's. [`Form::Flow`] for a node no YAML text wrote.
    #[must_use]
    pub fn form(self) -> Form {
        let blocks = &self.tree().blocks;
        match blocks.binary_search_by_key(&self.id(), |(id, _)| *id) {
            Ok(at) => Form::Block(blocks[at].1.map(|column| column as usize)),
            Err(_) => Form::Flow,
        }
    }

    /// The text, for a string.
    #[must_use]
    pub fn as_str(self) -> Option<&'a str> {
        match self.value() {
            Value::Str(text) => Some(text),
            _ => None,
        }
    }

    /// The type's name in messages: `null`, `boolean`, `integer`, `float`, `string`, `datetime`,
    /// `sequence`, `mapping`.
    #[must_use]
    pub fn type_name(self) -> &'static str {
        self.value().type_name()
    }

    /// The value of `key` in this mapping (a string key equal to `key`).
    #[must_use]
    pub fn get(self, key: &str) -> Option<Node<'a>> {
        self.entry(key).map(|entry| entry.value)
    }

    /// The entry of `key` in this mapping (a string key equal to `key`); the first one, in a
    /// document loaded keeping repeated keys.
    #[must_use]
    pub fn entry(self, key: &str) -> Option<Entry<'a>> {
        self.entries()?
            .iter()
            .find(|entry| entry.key.as_str() == Some(key))
    }

    /// Equal in type and value, without the positions or the written text: what two models
    /// holding the same data compare by. The tree is at most [`crate::node::MAX_DEPTH`] deep, so
    /// the recursion is bounded; one node of one tree is equal to itself without a walk, a
    /// `.nan` and its aliases included (two `.nan`s written apart are not equal, as `f64`s).
    #[must_use]
    pub fn same_value(self, other: Node<'_>) -> bool {
        if self.is_same(other) {
            return true;
        }
        match (self.value(), other.value()) {
            (Value::Seq(left), Value::Seq(right)) => {
                left.len() == right.len()
                    && left.iter().zip(right.iter()).all(|(l, r)| l.same_value(r))
            }
            (Value::Map(left), Value::Map(right)) => {
                left.len() == right.len()
                    && left
                        .iter()
                        .zip(right.iter())
                        .all(|(l, r)| l.key.same_value(r.key) && l.value.same_value(r.value))
            }
            (left, right) => left == right,
        }
    }

    /// Whether both handles are one node of one tree: an alias and its anchor are.
    #[must_use]
    pub fn is_same(self, other: Node<'_>) -> bool {
        Arc::ptr_eq(self.tree(), other.tree()) && self.id() == other.id()
    }

    /// At least the nodes a walk from this node can meet, every alias expanded in full: what a
    /// walk over the tree may spend. For a loaded document it is the loader's cap,
    /// [`crate::node::MAX_EXPANDED_NODES`] or [`crate::node::EXPANSION_FACTOR`] times the nodes
    /// written if that is more; for a tree built by hand ([`Builder`]), its nodes plus the
    /// bounds of the subtrees grafted into it. A walk bounded by it never stops early on a tree
    /// the loader or a builder made.
    #[must_use]
    pub fn expansion_bound(self) -> u64 {
        self.tree().expansion
    }

    /// An owning handle on a copy of this subtree, in a tree of its own: positions, written
    /// text and shared nodes as here, but none of the rest of the document (its other nodes,
    /// its source), which [`Node::to_ref`] keeps alive. For a small subtree kept after its
    /// document is dropped.
    #[must_use]
    pub fn detach(self) -> NodeRef {
        draft::detach(self)
    }
}

impl fmt::Debug for Node<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Node")
            .field("value", &DebugValue(*self))
            .field("start", &self.start())
            .field("end", &self.end())
            .field("text", &self.text())
            .finish()
    }
}

/// A node's value as the `Arc<Node>` tree's derived `Debug` wrote it: `Str("x")`, `Seq([..])`,
/// `Map([Entry { key: .., value: .. }])`.
struct DebugValue<'a>(Node<'a>);

impl fmt::Debug for DebugValue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0.value() {
            Value::Null => f.write_str("Null"),
            Value::Bool(flag) => f.debug_tuple("Bool").field(&flag).finish(),
            Value::Int(integer) => f.debug_tuple("Int").field(&integer).finish(),
            Value::Float(float) => f.debug_tuple("Float").field(&float).finish(),
            Value::Str(text) => f.debug_tuple("Str").field(&text).finish(),
            Value::Datetime(text) => f.debug_tuple("Datetime").field(&text).finish(),
            Value::Seq(items) => f.debug_tuple("Seq").field(&items).finish(),
            Value::Map(entries) => f.debug_tuple("Map").field(&entries).finish(),
        }
    }
}

/// Equal when the same type and value, positions and written text included. One node of one tree
/// is equal to itself without a walk, so comparing a tree of aliases costs its written nodes: a
/// `.nan` equals its own aliases, never another `.nan`.
impl PartialEq for Node<'_> {
    fn eq(&self, other: &Self) -> bool {
        if self.is_same(*other) {
            return true;
        }
        let (left, right) = (self.rec(), other.rec());
        left.start == right.start
            && left.end == right.end
            && self.text() == other.text()
            && self.value() == other.value()
    }
}

/// A scalar as YAML 1.2 writes it; a collection as `[...]` or `{...}`.
impl fmt::Display for Node<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value().fmt(f)
    }
}

impl<'a> Items<'a> {
    /// Whether there is none.
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// The first item.
    #[must_use]
    pub fn first(self) -> Option<Node<'a>> {
        self.get(0)
    }

    /// The last item.
    #[must_use]
    pub fn last(self) -> Option<Node<'a>> {
        self.len().checked_sub(1).and_then(|last| self.get(last))
    }

    /// The items, in order.
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Node<'a>> + ExactSizeIterator {
        self.into_iter()
    }
}

impl<'a> Iterator for ItemsIter<'a> {
    type Item = Node<'a>;

    fn next(&mut self) -> Option<Node<'a>> {
        self.front()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.count_left(), Some(self.count_left()))
    }
}

impl DoubleEndedIterator for ItemsIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.back()
    }
}

impl ExactSizeIterator for ItemsIter<'_> {}

impl<'a> IntoIterator for Items<'a> {
    type Item = Node<'a>;
    type IntoIter = ItemsIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.walk()
    }
}

/// No items: what a caller reads for a node that is not a sequence.
impl Default for Items<'_> {
    fn default() -> Self {
        Self::none(empty_tree())
    }
}

impl fmt::Debug for Items<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq for Items<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().zip(other.iter()).all(|(l, r)| l == r)
    }
}

impl<'a> Entries<'a> {
    /// Whether there is none.
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// The first entry.
    #[must_use]
    pub fn first(self) -> Option<Entry<'a>> {
        self.get(0)
    }

    /// The last entry.
    #[must_use]
    pub fn last(self) -> Option<Entry<'a>> {
        self.len().checked_sub(1).and_then(|last| self.get(last))
    }

    /// The entries, in the document's order.
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Entry<'a>> + ExactSizeIterator {
        self.into_iter()
    }
}

impl<'a> Iterator for EntriesIter<'a> {
    type Item = Entry<'a>;

    fn next(&mut self) -> Option<Entry<'a>> {
        self.front()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.count_left(), Some(self.count_left()))
    }
}

impl DoubleEndedIterator for EntriesIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.back()
    }
}

impl ExactSizeIterator for EntriesIter<'_> {}

impl<'a> IntoIterator for Entries<'a> {
    type Item = Entry<'a>;
    type IntoIter = EntriesIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.walk()
    }
}

/// No entries: what a caller reads for a node that is not a mapping.
impl Default for Entries<'_> {
    fn default() -> Self {
        Self::none(empty_tree())
    }
}

impl fmt::Debug for Entries<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq for Entries<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().zip(other.iter()).all(|(l, r)| l == r)
    }
}

impl fmt::Debug for NodeRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("NodeRef").field(&self.node()).finish()
    }
}

/// Equal when the nodes are ([`Node`]'s equality).
impl PartialEq for NodeRef {
    fn eq(&self, other: &Self) -> bool {
        self.node() == other.node()
    }
}

/// Why a [`Builder`] could not make a tree.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildError {
    /// A mapping key was a sequence or a mapping.
    KeyNotScalar,
    /// A mapping ended after a key with no value.
    KeyWithoutValue,
    /// [`Builder::end`] with no sequence or mapping open.
    NothingOpen,
    /// [`Builder::finish`] with a sequence or a mapping still open.
    Unfinished,
    /// A second node at the top level.
    SecondRoot,
    /// [`Builder::finish`] with no node.
    Empty,
    /// More nodes, children or text than a tree's `u32` indexes hold.
    TooLarge,
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::KeyNotScalar => "a mapping key must be a scalar",
            Self::KeyWithoutValue => "a mapping ended after a key with no value",
            Self::NothingOpen => "no sequence or mapping is open to end",
            Self::Unfinished => "a sequence or a mapping is still open",
            Self::SecondRoot => "a tree has one root",
            Self::Empty => "the tree has no node",
            Self::TooLarge => "the tree is too large",
        })
    }
}

impl std::error::Error for BuildError {}

/// Builds a tree by hand, in document order: scalars, and sequences and mappings opened with
/// [`Builder::seq`] / [`Builder::map`] and closed with [`Builder::end`]; in a mapping, nodes
/// alternate key, value. A misuse is kept and returned by [`Builder::finish`], so calls chain.
///
/// ```
/// use opentide_core::tree::{Builder, Scalar};
/// let mut b = Builder::new();
/// b.map().scalar(Scalar::Str("a"))
///     .scalar(Scalar::Int(1))
///     .end();
/// let tree = b.finish().unwrap();
/// assert_eq!(tree.node().get("a").and_then(|n| n.text()), None);
/// ```
#[derive(Default)]
pub struct Builder {
    draft: Draft,
}

impl Builder {
    /// An empty builder; every node it makes sits at [`Mark::default`] unless
    /// [`Builder::at`] says otherwise.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The position of the nodes made from here on: where the text they stand for starts.
    pub fn at(&mut self, mark: Mark) -> &mut Self {
        self.draft.at(mark);
        self
    }

    /// A scalar at the current position.
    pub fn scalar(&mut self, scalar: Scalar<'_>) -> &mut Self {
        let mark = self.draft.mark();
        self.scalar_between(scalar, mark, mark, None)
    }

    /// A scalar from `start` to `end`, with the text YAML wrote for a plain null, boolean or
    /// number ([`Node::text`]).
    pub fn scalar_between(
        &mut self,
        scalar: Scalar<'_>,
        start: Mark,
        end: Mark,
        text: Option<&str>,
    ) -> &mut Self {
        match Held::of(scalar) {
            Held::Bits(bits) => self.draft.bits(bits, start, end, text),
            Held::Text(value, datetime) => self.draft.text(value, datetime, start, end, text),
        }
        self
    }

    /// The subtree `node`, of any tree, copied as the next node, positions and written text
    /// included. A node an alias shares is copied once however often it is grafted, so a tree
    /// of aliases stays as small as it was written.
    pub fn graft(&mut self, node: Node<'_>) -> &mut Self {
        self.draft.graft(node);
        self
    }

    /// Opens a sequence.
    pub fn seq(&mut self) -> &mut Self {
        self.draft.open(false);
        self
    }

    /// Opens a mapping.
    pub fn map(&mut self) -> &mut Self {
        self.draft.open(true);
        self
    }

    /// Closes the sequence or mapping opened last; it ends at the current position.
    pub fn end(&mut self) -> &mut Self {
        self.draft.end();
        self
    }

    /// The tree built.
    ///
    /// # Errors
    ///
    /// The first misuse of the builder, or [`BuildError::Unfinished`] or [`BuildError::Empty`].
    pub fn finish(self) -> Result<NodeRef, BuildError> {
        self.draft.finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::load;

    const TEXT: &str = "\
a: 1\nb: 1.50\nc: ~\nd: true\ne: text\nf: [x, 2, {k: v}]\ng: &anchor {h: 1}\ni: *anchor\n";

    /// Reads the tree through handles into a shape with every position.
    fn shape(node: Node<'_>) -> String {
        match node.value() {
            Value::Seq(items) => {
                let inner: Vec<_> = items.iter().map(shape).collect();
                format!("[{}]", inner.join(","))
            }
            Value::Map(entries) => {
                let inner: Vec<_> = entries
                    .iter()
                    .map(|e| format!("{}:{}", shape(e.key), shape(e.value)))
                    .collect();
                format!("{{{}}}", inner.join(","))
            }
            other => format!(
                "{:?}@{}:{}-{}:{}~{:?}",
                other,
                node.start().line(),
                node.start().column(),
                node.end().line(),
                node.end().column(),
                node.text()
            ),
        }
    }

    #[test]
    fn handles_read_what_the_tree_holds() {
        let document = load(TEXT).unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(root.items(), None);
        assert_eq!(root.entries().unwrap().len(), 8);
        assert_eq!(root.get("a").unwrap().value(), Value::Int(1));
        assert_eq!(root.get("a").unwrap().text(), Some("1"));
        assert_eq!(root.get("b").unwrap().text(), Some("1.50"));
        assert_eq!(root.get("b").unwrap().value(), Value::Float(1.5));
        assert_eq!(root.get("c").unwrap().value(), Value::Null);
        assert_eq!(root.get("c").unwrap().text(), Some("~"));
        assert_eq!(root.get("d").unwrap().value(), Value::Bool(true));
        assert_eq!(root.get("e").unwrap().as_str(), Some("text"));
        assert_eq!(root.get("e").unwrap().text(), None);
        let f = root.get("f").unwrap().items().unwrap();
        assert_eq!(f.len(), 3);
        assert_eq!(f.get(1).unwrap().value(), Value::Int(2));
        assert_eq!(f.get(3), None);
        assert_eq!(root.get("missing"), None);
        assert_eq!(root.entry("d").unwrap().key.as_str(), Some("d"));
        assert_eq!(root.get("d").unwrap().type_name(), "boolean");
        assert_eq!(root.get("f").unwrap().to_string(), "[...]");
        assert_eq!(shape(root), shape(document.root_ref().unwrap().node()));
    }

    #[test]
    fn debug_writes_what_the_arc_tree_wrote() {
        let document = load("a: [1, x]\n").unwrap();
        let root = document.root_node().unwrap();
        let text = format!("{root:?}");
        assert!(
            text.starts_with(
                "Node { value: Map([Entry { key: Node { value: Str(\"a\"), start: Mark { index: 0, line: 1, column: 1 }"
            ),
            "{text}"
        );
        assert!(text.contains("value: Seq([Node { value: Int(1)"), "{text}");
        assert!(text.contains("text: Some(\"1\") }"), "{text}");
    }

    /// The nodes a walk meets from `node`, every alias expanded.
    fn expanded(node: Node<'_>) -> u64 {
        match node.value() {
            Value::Seq(items) => 1 + items.iter().map(expanded).sum::<u64>(),
            Value::Map(entries) => {
                1 + entries
                    .iter()
                    .map(|e| expanded(e.key) + expanded(e.value))
                    .sum::<u64>()
            }
            _ => 1,
        }
    }

    #[test]
    fn the_expansion_bound_is_the_loaders_cap_and_covers_every_graft() {
        use crate::node::{EXPANSION_FACTOR, MAX_EXPANDED_NODES};
        let document = load(TEXT).unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(root.expansion_bound(), MAX_EXPANDED_NODES);
        // Four levels of ten aliases: 11 111 nodes from 41 written.
        let bomb = "a: &a [x, x, x, x, x, x, x, x, x, x]\n\
                    b: &b [*a, *a, *a, *a, *a, *a, *a, *a, *a, *a]\n\
                    c: &c [*b, *b, *b, *b, *b, *b, *b, *b, *b, *b]\n\
                    d: [*c, *c, *c, *c, *c, *c, *c, *c, *c, *c]\n";
        let document = load(bomb).unwrap();
        let root = document.root_node().unwrap();
        assert!(expanded(root) <= root.expansion_bound());
        // A large file's cap is ten times its nodes, and so is its bound.
        let large = (0..20_000).fold(String::new(), |mut text, i| {
            text.push_str(&format!("k{i}: {i}\n"));
            text
        });
        let document = load(&large).unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(root.expansion_bound(), 40_001 * EXPANSION_FACTOR);
        // Grafted twice, a subtree of aliases counts twice, however small its copy.
        let shared = load(bomb).unwrap();
        let d = shared.root_node().unwrap().get("d").unwrap();
        let mut b = Builder::new();
        b.seq().graft(d).graft(d).end();
        let built = b.finish().unwrap();
        assert_eq!(expanded(built.node()), 1 + 2 * expanded(d));
        assert!(expanded(built.node()) <= built.node().expansion_bound());
        // A tree built by hand, with no graft, is bounded by its nodes.
        let mut b = Builder::new();
        b.seq().scalar(Scalar::Int(1)).scalar(Scalar::Int(2)).end();
        assert_eq!(b.finish().unwrap().node().expansion_bound(), 3);
    }

    #[test]
    fn an_alias_is_its_anchor() {
        let document = load(TEXT).unwrap();
        let root = document.root_node().unwrap();
        assert!(root.get("g").unwrap().is_same(root.get("i").unwrap()));
        assert!(!root.get("g").unwrap().is_same(root.get("f").unwrap()));
    }

    #[test]
    fn a_builder_makes_what_the_loader_reads() {
        let document = load("a: [1, x]\nb: ~\n").unwrap();
        let loaded = document.root_node().unwrap();
        let mut b = Builder::new();
        let at = |n: Node<'_>| (n.start(), n.end());
        let (start, end) = at(loaded);
        b.at(start).map();
        for entry in loaded.entries().unwrap().iter() {
            let (ks, ke) = at(entry.key);
            b.scalar_between(Scalar::Str(entry.key.as_str().unwrap()), ks, ke, None);
            match entry.value.value() {
                Value::Seq(items) => {
                    b.at(entry.value.start()).seq();
                    for item in items {
                        let (s, e) = at(item);
                        let scalar = match item.value() {
                            Value::Int(n) => Scalar::Int(n),
                            Value::Str(t) => Scalar::Str(t),
                            _ => unreachable!(),
                        };
                        b.scalar_between(scalar, s, e, item.text());
                    }
                    b.at(entry.value.end()).end();
                }
                _ => {
                    let (s, e) = at(entry.value);
                    b.scalar_between(Scalar::Null, s, e, entry.value.text());
                }
            }
        }
        b.at(end).end();
        let built = b.finish().unwrap();
        assert_eq!(built.node(), loaded);
        assert_eq!(shape(built.node()), shape(loaded));
    }

    #[test]
    fn a_builder_refuses_what_is_not_a_tree() {
        let finish = |f: fn(&mut Builder)| {
            let mut b = Builder::new();
            f(&mut b);
            b.finish().unwrap_err()
        };
        assert_eq!(finish(|_| {}), BuildError::Empty);
        assert_eq!(
            finish(|b| {
                b.seq();
            }),
            BuildError::Unfinished
        );
        assert_eq!(
            finish(|b| {
                b.end();
            }),
            BuildError::NothingOpen
        );
        assert_eq!(
            finish(|b| {
                b.scalar(Scalar::Null).scalar(Scalar::Null);
            }),
            BuildError::SecondRoot
        );
        assert_eq!(
            finish(|b| {
                b.map().seq().end().end();
            }),
            BuildError::KeyNotScalar
        );
        assert_eq!(
            finish(|b| {
                b.map().scalar(Scalar::Str("k")).end();
            }),
            BuildError::KeyWithoutValue
        );
    }

    #[test]
    fn a_grafted_subtree_is_copied_with_its_positions() {
        let document = load("a: [1, {b: x}]\n").unwrap();
        let a = document.root_node().unwrap().get("a").unwrap();
        let mut b = Builder::new();
        b.seq().graft(a).graft(a).end();
        let built = b.finish().unwrap();
        let items = built.node().items().unwrap();
        assert_eq!(items.get(0).unwrap(), a);
        assert_eq!(items.get(1).unwrap(), a);
        assert_eq!(shape(items.get(1).unwrap()), shape(a));
        // No alias shares it, so each graft is its own copy.
        assert!(!items.get(0).unwrap().is_same(items.get(1).unwrap()));
    }

    /// A builder that grafts the anchors of trees dropped one after another grafts each one's
    /// own nodes: a dropped tree's address, taken by the next, never answers for its nodes.
    #[test]
    fn a_graft_from_a_dropped_tree_is_not_mistaken_for_the_next() {
        let mut b = Builder::new();
        b.seq();
        for i in 0..50 {
            let document = load(&format!("a: &x v{i}\nb: *x\n")).unwrap();
            b.graft(document.root_node().unwrap().get("a").unwrap());
        }
        b.end();
        let built = b.finish().unwrap();
        let items = built.node().items().unwrap();
        let values: Vec<&str> = items.iter().filter_map(|item| item.as_str()).collect();
        let expected: Vec<String> = (0..50).map(|i| format!("v{i}")).collect();
        assert_eq!(values, expected);
    }

    /// A detached subtree is the same node, positions and written text included, in a tree
    /// of its own that holds only it: it keeps nothing else of its document.
    #[test]
    fn a_detached_subtree_is_the_node_alone() {
        let text = "name: x\nmetadata:\n  uuid: 0x1F\n  tags: [a, b]\nbody: [1, 2, 3, 4, 5, 6]\n";
        let document = load(text).unwrap();
        let metadata = document.root_node().unwrap().get("metadata").unwrap();
        let detached = metadata.detach();
        assert_eq!(detached.node(), metadata);
        assert_eq!(detached.node().get("uuid").unwrap().text(), Some("0x1F"));
        assert!(!detached.node().is_same(metadata));
        assert!(detached.tree().nodes().len() < metadata.tree().nodes().len());
        assert!(detached.tree().source.is_empty());
    }

    #[test]
    fn a_graft_keeps_aliases_shared() {
        let text = "\
l0: &l0 [a, a, a, a, a, a, a, a, a, a]
l1: &l1 [*l0, *l0, *l0, *l0, *l0, *l0, *l0, *l0, *l0, *l0]
l2: &l2 [*l1, *l1, *l1, *l1, *l1, *l1, *l1, *l1, *l1, *l1]
l3: [*l2, *l2, *l2, *l2, *l2, *l2, *l2, *l2, *l2, *l2]
";
        let document = load(text).unwrap();
        let root = document.root_node().unwrap();
        let mut b = Builder::new();
        b.graft(root).graft(root);
        assert_eq!(b.finish().unwrap_err(), BuildError::SecondRoot);
        let mut b = Builder::new();
        b.graft(root);
        let built = b.finish().unwrap();
        assert_eq!(built.node(), root);
        // The nodes written (about 50), not the 11,110 the aliases expand to.
        assert!(
            built.tree().nodes().len() < 100,
            "{}",
            built.tree().nodes().len()
        );
        let l3 = built.node().get("l3").unwrap().items().unwrap();
        assert!(l3.get(0).unwrap().is_same(l3.get(9).unwrap()));
        let l0 = built.node().get("l0").unwrap();
        let deep = l3.get(3).unwrap().items().unwrap().get(0).unwrap();
        let deep = deep.items().unwrap().get(0).unwrap();
        assert!(deep.is_same(l0));
    }

    /// What a sized iterator says of itself, at every step from either end.
    #[test]
    fn items_and_entries_say_exactly_how_many_are_left() {
        let document = load("a: [1, 2, 3]\nb: []\nc: {x: 1, y: 2, z: 3}\nd: {}\n").unwrap();
        let root = document.root_node().unwrap();
        let items = root.get("a").unwrap().items().unwrap();
        assert!(!items.is_empty());
        assert!(root.get("b").unwrap().items().unwrap().is_empty());
        let mut left = items.iter();
        assert_eq!(left.size_hint(), (3, Some(3)));
        left.next();
        assert_eq!(left.size_hint(), (2, Some(2)));
        left.next_back();
        left.next();
        assert_eq!(left.size_hint(), (0, Some(0)));

        let entries = root.get("c").unwrap().entries().unwrap();
        assert!(!entries.is_empty());
        assert!(root.get("d").unwrap().entries().unwrap().is_empty());
        let mut left = entries.iter();
        assert_eq!(left.size_hint(), (3, Some(3)));
        left.next_back();
        assert_eq!(left.size_hint(), (2, Some(2)));
        left.next();
        left.next_back();
        assert_eq!(left.size_hint(), (0, Some(0)));
    }

    /// A scalar, and a collection, made after [`Builder::at`] sit at that position.
    #[test]
    fn a_builder_puts_what_it_makes_at_the_position_set() {
        let document = load("a:\n  - text\n").unwrap();
        let root = document.root_node().unwrap();
        let mark = root
            .get("a")
            .unwrap()
            .items()
            .unwrap()
            .get(0)
            .unwrap()
            .start();
        assert_ne!(mark, Mark::default());
        let mut b = Builder::new();
        b.at(mark).seq().scalar(Scalar::Null).end();
        let built = b.finish().unwrap();
        let seq = built.node();
        let scalar = seq.items().unwrap().get(0).unwrap();
        assert_eq!((scalar.start(), scalar.end()), (mark, mark));
        assert_eq!((seq.start(), seq.end()), (mark, mark));
    }

    #[test]
    fn items_and_entries_read_like_slices() {
        let document = load("a: [1, 2, 3]\nb: x\n").unwrap();
        let root = document.root_node().unwrap();
        let entries = root.entries().unwrap();
        assert_eq!((entries.len(), entries.is_empty()), (2, false));
        assert_eq!(entries.first().unwrap().key.as_str(), Some("a"));
        assert_eq!(entries.last().unwrap().key.as_str(), Some("b"));
        assert_eq!(entries.get(2), None);
        assert_eq!(
            entries
                .iter()
                .rev()
                .map(|e| e.key.as_str().unwrap())
                .collect::<Vec<_>>(),
            ["b", "a"]
        );
        assert_eq!(entries.into_iter().count(), 2);
        let items = root.get("a").unwrap().items().unwrap();
        assert_eq!(items.first().unwrap().value(), Value::Int(1));
        assert_eq!(items.last().unwrap().value(), Value::Int(3));
        let pairs: Vec<_> = items
            .iter()
            .zip(items.iter().rev())
            .map(|(f, l)| (f.value(), l.value()))
            .collect();
        assert_eq!(pairs[0], (Value::Int(1), Value::Int(3)));
        assert_eq!(items.into_iter().count(), 3);
        let mut keys = Vec::new();
        for entry in entries {
            keys.push(entry.key.as_str().unwrap());
        }
        assert_eq!(keys, ["a", "b"]);
        assert!(Items::default().is_empty() && Entries::default().is_empty());
        assert_eq!(Items::default().first(), None);
        assert_eq!(Entries::default().iter().count(), 0);
        let empty = load("[]\n").unwrap();
        let none = empty.root_node().unwrap().items().unwrap();
        assert!(none.is_empty());
        assert_eq!((none.first(), none.last()), (None, None));
    }

    #[test]
    fn same_value_ignores_positions() {
        let one = load("a: [1, {b: 2.0}]\n").unwrap();
        let two = load("a:   [1,\n  {b: 2.0}]\n").unwrap();
        let other = load("a: [1, {b: 2.5}]\n").unwrap();
        let (one, two, other) = (
            one.root_node().unwrap(),
            two.root_node().unwrap(),
            other.root_node().unwrap(),
        );
        assert_ne!(one, two);
        assert!(one.same_value(two));
        assert!(!one.same_value(other));
    }

    #[test]
    fn an_owning_handle_outlives_its_document() {
        let document = load("a: {b: [x]}\n").unwrap();
        let kept = document
            .root_node()
            .unwrap()
            .get("a")
            .unwrap()
            .get("b")
            .unwrap()
            .to_ref();
        drop(document);
        assert_eq!(kept.node().items().unwrap().len(), 1);
        assert_eq!(
            NodeRef::null_at(Mark::new(0, 1, 1)).node().value(),
            Value::Null
        );
    }

    #[test]
    fn a_tree_is_three_buffers() {
        let text = (0..2_000)
            .map(|n| format!("key{n}: [value {n}, {n}, {{k: v}}]\n"))
            .collect::<Vec<_>>()
            .concat();
        let document = load(&text).unwrap();
        let tree = document.root_ref().unwrap();
        let bytes = tree.tree().capacity_bytes();
        // 2,000 entries of 7 nodes: 14,001 records of 40 bytes and their children, and less
        // text than the source.
        assert!(bytes < 14_001 * (40 + 4) + text.len(), "{bytes}");
    }

    #[test]
    fn handles_cross_threads() {
        fn needs<T: Send + Sync>() {}
        needs::<NodeRef>();
    }

    #[test]
    fn a_datetime_scalar_reads_back_as_a_datetime() {
        let mut builder = Builder::new();
        builder.scalar(Scalar::Datetime("1979-05-27T07:32:00Z"));
        let built = builder.finish().unwrap();
        assert_eq!(
            built.node().value(),
            Value::Datetime("1979-05-27T07:32:00Z")
        );
    }

    #[test]
    fn a_grafted_boolean_keeps_its_value() {
        for flag in [true, false] {
            let mut source = Builder::new();
            source.scalar(Scalar::Bool(flag));
            let source = source.finish().unwrap();
            let mut copy = Builder::new();
            copy.graft(source.node());
            let copy = copy.finish().unwrap();
            assert_eq!(copy.node().value(), Value::Bool(flag));
        }
    }

    #[test]
    fn a_repeated_float_key_is_a_duplicate_not_a_complex_key() {
        for text in ["1.5: a\n1.5: b\n", ".nan: a\n.nan: b\n"] {
            let error = load(text).unwrap_err();
            assert_eq!(
                error.kind,
                crate::node::LoadErrorKind::DuplicateKey,
                "{text}"
            );
        }
        // Different floats are different keys.
        assert!(load("1.5: a\n2.5: b\n").is_ok());
    }

    #[test]
    fn a_document_from_a_loaded_node_still_reads_its_block_scalars_as_blocks() {
        let text = "a:\n  q: |\n    x\n";
        let root = load(text).unwrap().root_node().unwrap().to_ref();
        let document = crate::node::Document::from_tree(text, &root);
        let q = document.root_node().unwrap().get("a").unwrap().get("q");
        assert_eq!(q.unwrap().form(), Form::Block(Some(2)));
    }

    #[test]
    fn a_document_from_a_built_tree_keeps_its_nodes_root_and_expansion_bound() {
        let loaded = load("a: &x [1, 2]\nb: *x\n").unwrap();
        let mut builder = Builder::new();
        builder.map().scalar(Scalar::Str("k"));
        builder.graft(loaded.root_node().unwrap().get("b").unwrap());
        builder.end();
        let built = builder.finish().unwrap();
        let bound = built.node().expansion_bound();
        // The bound is more than the records written: it counts the graft's tree too.
        assert!(bound > 4, "{bound}");

        let document = crate::node::Document::from_tree("k: [1, 2]\n", &built);
        let root = document.root_node().unwrap();
        assert_eq!(root.expansion_bound(), bound);
        assert_eq!(root.get("k").unwrap().items().unwrap().len(), 2);
    }

    #[test]
    fn a_tree_debug_names_its_node_count_and_root() {
        let document = load("a: 1\n").unwrap();
        let text = format!("{:?}", document.root_ref().unwrap().tree());
        assert!(text.starts_with("Tree { nodes: 3, root: Some("), "{text}");
        assert!(text.ends_with(", .. }"), "{text}");
    }

    #[test]
    fn a_repeated_scalar_key_is_reported_as_the_key_it_is() {
        for (text, key) in [
            ("~: a\n~: b\n", "null"),
            ("true: a\ntrue: b\n", "true"),
            ("false: a\nfalse: b\n", "false"),
            ("7: a\n7: b\n", "7"),
        ] {
            let error = load(text).unwrap_err();
            assert_eq!(
                error.kind,
                crate::node::LoadErrorKind::DuplicateKey,
                "{text}"
            );
            assert!(
                error
                    .problem
                    .contains(&format!("the key '{key}' is repeated")),
                "{}",
                error.problem
            );
        }
        assert!(load("true: a\nfalse: b\n~: c\n").is_ok());
    }

    #[test]
    fn a_grafted_anchor_stays_one_node_when_the_copy_is_grafted_again() {
        let loaded = load("a: &x 1\nb: *x\nc: &y text\nd: *y\n").unwrap();
        let mut first = Builder::new();
        first.graft(loaded.root_node().unwrap());
        let first = first.finish().unwrap();
        // The map, four keys and two shared values.
        assert_eq!(first.tree().node_count(), 7);
        let mut second = Builder::new();
        second.graft(first.node());
        let second = second.finish().unwrap();
        assert_eq!(second.tree().node_count(), 7);
    }

    /// #2945: a source tree with no shared node gets no table (a graft of a leaf out of a large
    /// document does not cost the document), and one with shared nodes gets one, found again by
    /// the next graft out of it.
    #[test]
    fn only_a_tree_with_shared_nodes_gets_a_memo_table() {
        let plain = load("a: 1\nb: [2, 3]\n").unwrap();
        let aliased = load("a: &x [1, 2]\nb: *x\nc: 3\n").unwrap();
        let mut b = Builder::new();
        b.seq();
        b.graft(plain.root_node().unwrap().get("b").unwrap());
        assert!(b.draft.table_sizes().is_empty());
        let a = aliased.root_node().unwrap().get("a").unwrap();
        b.graft(a);
        let nodes = aliased.root_node().unwrap().tree().nodes().len();
        assert_eq!(b.draft.table_sizes(), [nodes]);
        // The anchor again, from the same table: one copy, not two.
        b.graft(aliased.root_node().unwrap().get("b").unwrap());
        assert_eq!(b.draft.table_sizes(), [nodes]);
        b.end();
        let built = b.finish().unwrap();
        // The sequence, `[2, 3]` (three), and `[1, 2]` (three) once.
        assert_eq!(built.tree().node_count(), 7);
    }

    #[test]
    fn a_copied_scalar_no_alias_shares_is_copied_again_each_time() {
        let mut plain = Builder::new();
        plain.scalar(Scalar::Int(1));
        let plain = plain.finish().unwrap();
        let mut copy = Builder::new();
        copy.graft(plain.node());
        let copy = copy.finish().unwrap();
        let mut twice = Builder::new();
        twice.seq().graft(copy.node()).graft(copy.node()).end();
        let twice = twice.finish().unwrap();
        // The sequence and one scalar each: nothing is memoised that no alias shared.
        assert_eq!(twice.tree().node_count(), 3);
    }
}
