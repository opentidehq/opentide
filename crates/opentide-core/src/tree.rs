//! Reading and building the YAML node tree through handles (ADR 0019, #1595).
//!
//! [`Node`] is a `Copy` borrowed handle on one node of a [`crate::node::Document`]'s tree;
//! [`NodeRef`] is an owning one, for code that keeps a subtree past the call that found it (the
//! workspace index, the Tide objects, `Any`); [`Builder`] is the one way to make a tree by hand
//! (the TOML reader, the models' `Any`, migrations, tests).
//!
//! Callers read a tree only through these types, never through its storage, so the storage can
//! change (from one `Arc` per node to one arena per document) without another edit to them.

use std::fmt;
use std::sync::Arc;

use crate::node::{self as storage, Mark};

/// A borrowed handle on one node: `Copy`, tied to the tree it reads.
#[derive(Clone, Copy)]
pub struct Node<'a>(&'a Arc<storage::Node>);

/// A node and the tree that holds it, owned: `Clone` is one reference-count increment, and the
/// handle is `Send + Sync`.
#[derive(Debug, Clone, PartialEq)]
pub struct NodeRef(Arc<storage::Node>);

/// A key and its value in a mapping.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Entry<'a> {
    /// The key node, a scalar.
    pub key: Node<'a>,
    /// The value node.
    pub value: Node<'a>,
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
    /// A TOML date-time, as written; only a configuration file holds one.
    Datetime(&'a str),
    /// A sequence.
    Seq(Items<'a>),
    /// A mapping, in the document's order, keys unique.
    Map(Entries<'a>),
}

/// The items of a sequence, in order.
#[derive(Clone, Copy)]
pub struct Items<'a>(&'a [Arc<storage::Node>]);

/// The entries of a mapping, in the document's order.
#[derive(Clone, Copy)]
pub struct Entries<'a>(&'a [storage::Entry]);

impl<'a> Node<'a> {
    pub(crate) fn new(node: &'a Arc<storage::Node>) -> Self {
        Self(node)
    }

    /// What the node holds.
    #[must_use]
    pub fn value(self) -> Value<'a> {
        match &self.0.value {
            storage::Value::Null => Value::Null,
            storage::Value::Bool(flag) => Value::Bool(*flag),
            storage::Value::Int(integer) => Value::Int(*integer),
            storage::Value::Float(float) => Value::Float(*float),
            storage::Value::Str(text) => Value::Str(text),
            storage::Value::Datetime(text) => Value::Datetime(text),
            storage::Value::Seq(items) => Value::Seq(Items(items)),
            storage::Value::Map(entries) => Value::Map(Entries(entries)),
        }
    }

    /// Where the node starts (its anchor or tag, when it has one).
    #[must_use]
    pub fn start(self) -> Mark {
        self.0.start
    }

    /// Where it ends: just after a scalar; at the token after a block collection.
    #[must_use]
    pub fn end(self) -> Mark {
        self.0.end
    }

    /// A plain scalar that YAML resolves to null, a boolean or a number, as written (`1.50`,
    /// `True`, `~`); `None` for a string, a collection and a node no YAML text wrote.
    #[must_use]
    pub fn text(self) -> Option<&'a str> {
        self.0.text.as_deref()
    }

    /// The text, for a string.
    #[must_use]
    pub fn as_str(self) -> Option<&'a str> {
        match self.value() {
            Value::Str(text) => Some(text),
            _ => None,
        }
    }

    /// The items, for a sequence.
    #[must_use]
    pub fn items(self) -> Option<Items<'a>> {
        match self.value() {
            Value::Seq(items) => Some(items),
            _ => None,
        }
    }

    /// The entries, for a mapping.
    #[must_use]
    pub fn entries(self) -> Option<Entries<'a>> {
        match self.value() {
            Value::Map(entries) => Some(entries),
            _ => None,
        }
    }

    /// The type's name in messages: `null`, `boolean`, `integer`, `float`, `string`, `datetime`,
    /// `sequence`, `mapping`.
    #[must_use]
    pub fn type_name(self) -> &'static str {
        self.0.value.type_name()
    }

    /// The value of `key` in this mapping (a string key equal to `key`).
    #[must_use]
    pub fn get(self, key: &str) -> Option<Node<'a>> {
        self.entry(key).map(|entry| entry.value)
    }

    /// The entry of `key` in this mapping (a string key equal to `key`).
    #[must_use]
    pub fn entry(self, key: &str) -> Option<Entry<'a>> {
        self.entries()?
            .iter()
            .find(|entry| entry.key.as_str() == Some(key))
    }

    /// Equal in type and value, without the positions or the written text: what two models
    /// holding the same data compare by. The tree is at most [`crate::node::MAX_DEPTH`] deep, so
    /// the recursion is bounded.
    #[must_use]
    pub fn same_value(self, other: Node<'_>) -> bool {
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
        Arc::ptr_eq(self.0, other.0)
    }

    /// An owning handle on this node.
    #[must_use]
    pub fn to_ref(self) -> NodeRef {
        NodeRef(Arc::clone(self.0))
    }

    /// A handle on a node of the old storage: the bridge for a crate not yet migrated
    /// (ADR 0019); removed with that storage.
    #[doc(hidden)]
    #[must_use]
    pub fn from_legacy(node: &'a Arc<storage::Node>) -> Self {
        Self(node)
    }

    /// The node in the old storage: the bridge for a crate not yet migrated (ADR 0019);
    /// removed with that storage.
    #[doc(hidden)]
    #[must_use]
    pub fn legacy(self) -> &'a Arc<storage::Node> {
        self.0
    }
}

impl fmt::Debug for Node<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Equal when the same type and value, positions and written text included.
impl PartialEq for Node<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

/// A scalar as YAML 1.2 writes it; a collection as `[...]` or `{...}`.
impl fmt::Display for Node<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.value.fmt(f)
    }
}

impl<'a> Items<'a> {
    /// How many items.
    #[must_use]
    pub fn len(self) -> usize {
        self.0.len()
    }

    /// Whether there are none.
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    /// The item at `index`.
    #[must_use]
    pub fn get(self, index: usize) -> Option<Node<'a>> {
        self.0.get(index).map(Node::new)
    }

    /// The first item.
    #[must_use]
    pub fn first(self) -> Option<Node<'a>> {
        self.get(0)
    }

    /// The last item.
    #[must_use]
    pub fn last(self) -> Option<Node<'a>> {
        self.0.last().map(Node::new)
    }

    /// The items, in order.
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Node<'a>> + ExactSizeIterator {
        self.0.iter().map(Node::new)
    }
}

impl<'a> IntoIterator for Items<'a> {
    type Item = Node<'a>;
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, Arc<storage::Node>>,
        fn(&'a Arc<storage::Node>) -> Node<'a>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(Node::new as fn(_) -> _)
    }
}

/// No items: what a caller reads for a node that is not a sequence.
impl Default for Items<'_> {
    fn default() -> Self {
        Self(&[])
    }
}

impl fmt::Debug for Items<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq for Items<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<'a> Entries<'a> {
    /// How many entries.
    #[must_use]
    pub fn len(self) -> usize {
        self.0.len()
    }

    /// Whether there are none.
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    /// The entry at `index`.
    #[must_use]
    pub fn get(self, index: usize) -> Option<Entry<'a>> {
        self.0.get(index).map(Self::entry)
    }

    /// The first entry.
    #[must_use]
    pub fn first(self) -> Option<Entry<'a>> {
        self.get(0)
    }

    /// The last entry.
    #[must_use]
    pub fn last(self) -> Option<Entry<'a>> {
        self.0.last().map(Self::entry)
    }

    fn entry(entry: &storage::Entry) -> Entry<'_> {
        Entry {
            key: Node::new(&entry.key),
            value: Node::new(&entry.value),
        }
    }

    /// The entries, in the document's order.
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Entry<'a>> + ExactSizeIterator {
        self.0.iter().map(Self::entry)
    }
}

/// The entries, in the document's order, as [`Entries::iter`] yields them.
impl<'a> IntoIterator for Entries<'a> {
    type Item = Entry<'a>;
    type IntoIter =
        std::iter::Map<std::slice::Iter<'a, storage::Entry>, fn(&'a storage::Entry) -> Entry<'a>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(Self::entry as fn(_) -> _)
    }
}

/// No entries: what a caller reads for a node that is not a mapping.
impl Default for Entries<'_> {
    fn default() -> Self {
        Self(&[])
    }
}

impl fmt::Debug for Entries<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq for Entries<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl NodeRef {
    pub(crate) fn from_storage(node: Arc<storage::Node>) -> Self {
        Self(node)
    }

    /// The node, borrowed.
    #[must_use]
    pub fn node(&self) -> Node<'_> {
        Node::new(&self.0)
    }

    /// A null node at `mark`, alone in its tree: what a missing document reads as.
    #[must_use]
    pub fn null_at(mark: Mark) -> Self {
        Self(Arc::new(storage::Node {
            value: storage::Value::Null,
            start: mark,
            end: mark,
            text: None,
        }))
    }

    /// An owning handle on a node of the old storage: the bridge for a crate not yet migrated
    /// (ADR 0019); removed with that storage.
    #[doc(hidden)]
    #[must_use]
    pub fn from_legacy(node: Arc<storage::Node>) -> Self {
        Self(node)
    }

    /// The node in the old storage: the bridge for a crate not yet migrated (ADR 0019);
    /// removed with that storage.
    #[doc(hidden)]
    #[must_use]
    pub fn legacy(&self) -> &Arc<storage::Node> {
        &self.0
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

/// Why a [`Builder`] could not make a tree.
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
        })
    }
}

impl std::error::Error for BuildError {}

enum Open {
    Seq {
        start: Mark,
        items: Vec<Arc<storage::Node>>,
    },
    Map {
        start: Mark,
        entries: Vec<storage::Entry>,
        key: Option<Arc<storage::Node>>,
    },
}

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
    open: Vec<Open>,
    root: Option<Arc<storage::Node>>,
    error: Option<BuildError>,
    mark: Mark,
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
        self.mark = mark;
        self
    }

    /// A scalar at the current position.
    pub fn scalar(&mut self, scalar: Scalar<'_>) -> &mut Self {
        self.scalar_between(scalar, self.mark, self.mark, None)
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
        let value = match scalar {
            Scalar::Null => storage::Value::Null,
            Scalar::Bool(flag) => storage::Value::Bool(flag),
            Scalar::Int(integer) => storage::Value::Int(integer),
            Scalar::Float(float) => storage::Value::Float(float),
            Scalar::Str(text) => storage::Value::Str(text.into()),
            Scalar::Datetime(text) => storage::Value::Datetime(text.into()),
        };
        let node = Arc::new(storage::Node {
            value,
            start,
            end,
            text: text.map(Arc::from),
        });
        self.attach(node)
    }

    /// The subtree `node`, of any tree, as the next node. It is shared, not copied.
    pub fn graft(&mut self, node: Node<'_>) -> &mut Self {
        self.attach(Arc::clone(node.0))
    }

    /// Opens a sequence.
    pub fn seq(&mut self) -> &mut Self {
        self.open.push(Open::Seq {
            start: self.mark,
            items: Vec::new(),
        });
        self
    }

    /// Opens a mapping.
    pub fn map(&mut self) -> &mut Self {
        self.open.push(Open::Map {
            start: self.mark,
            entries: Vec::new(),
            key: None,
        });
        self
    }

    /// Closes the sequence or mapping opened last; it ends at the current position.
    pub fn end(&mut self) -> &mut Self {
        let end = self.mark;
        let node = match self.open.pop() {
            Some(Open::Seq { start, items }) => storage::Node {
                value: storage::Value::Seq(items),
                start,
                end,
                text: None,
            },
            Some(Open::Map {
                start,
                entries,
                key,
            }) => {
                if key.is_some() {
                    self.fail(BuildError::KeyWithoutValue);
                }
                storage::Node {
                    value: storage::Value::Map(entries),
                    start,
                    end,
                    text: None,
                }
            }
            None => {
                self.fail(BuildError::NothingOpen);
                return self;
            }
        };
        self.attach(Arc::new(node))
    }

    /// The tree built.
    ///
    /// # Errors
    ///
    /// The first misuse of the builder, or [`BuildError::Unfinished`] or [`BuildError::Empty`].
    pub fn finish(self) -> Result<NodeRef, BuildError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if !self.open.is_empty() {
            return Err(BuildError::Unfinished);
        }
        self.root
            .map(NodeRef::from_storage)
            .ok_or(BuildError::Empty)
    }

    fn fail(&mut self, error: BuildError) {
        self.error.get_or_insert(error);
    }

    fn attach(&mut self, node: Arc<storage::Node>) -> &mut Self {
        match self.open.last_mut() {
            None if self.root.is_some() => self.fail(BuildError::SecondRoot),
            None => self.root = Some(node),
            Some(Open::Seq { items, .. }) => items.push(node),
            Some(Open::Map { entries, key, .. }) => match key.take() {
                Some(key) => entries.push(storage::Entry { key, value: node }),
                None if matches!(node.value, storage::Value::Seq(_) | storage::Value::Map(_)) => {
                    self.fail(BuildError::KeyNotScalar);
                }
                None => *key = Some(node),
            },
        }
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::load;

    const TEXT: &str = "\
a: 1\nb: 1.50\nc: ~\nd: true\ne: text\nf: [x, 2, {k: v}]\ng: &anchor {h: 1}\ni: *anchor\n";

    /// Reads the tree through handles into the same shape the storage prints.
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
    fn handles_read_what_the_storage_holds() {
        let document = load(TEXT).unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(root.items(), None);
        assert_eq!(root.entries().unwrap().len(), 8);
        assert_eq!(root.get("a").unwrap().value(), Value::Int(1));
        assert_eq!(root.get("b").unwrap().text(), Some("1.50"));
        assert_eq!(root.get("c").unwrap().value(), Value::Null);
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
    fn a_grafted_subtree_is_shared() {
        let document = load("a: [1, 2]\n").unwrap();
        let a = document.root_node().unwrap().get("a").unwrap();
        let mut b = Builder::new();
        b.seq().graft(a).graft(a).end();
        let built = b.finish().unwrap();
        let items = built.node().items().unwrap();
        assert!(items.get(0).unwrap().is_same(a));
        assert!(items.get(1).unwrap().is_same(a));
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
    fn handles_cross_threads() {
        fn needs<T: Send + Sync>() {}
        needs::<NodeRef>();
    }
}
