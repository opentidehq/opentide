//! A document's tree and the handles that read it ([`super`], ADR 0019). Proved with Verus
//! (#4807, `.agents/skills/verus/SKILL.md`):
//!
//! - **A handle always reads its own tree.** [`Node`], [`NodeRef`], [`Items`], [`Entries`] and
//!   their iterators hold a tree and ids, and that every id is one of that tree's records is their
//!   type invariant. Their fields are private to this module, so no other code can pair a tree
//!   with another tree's id, and no read is out of bounds.
//! - **A read is the record's.** [`Node::items`] and [`Node::entries`] are there exactly for a
//!   sequence and a mapping, and hold its children, in order and in full (`children_of`); the
//!   iterators give each of them once, from both ends; [`Node::string`] is there exactly for a
//!   string or a date-time, and is its text.
//!
//! A normal build erases the specs and proofs.

use std::fmt;
use std::sync::Arc;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

use super::arena::{Bits, DATETIME, KIND_MASK, MAP, NodeId, Nodes, Rec, SEQ, STR, Writer};
#[cfg(verus_keep_ghost)]
use super::arena::{
    Buf, NULL, child_count, is_text, kind_of, lemma_same_tree_refl, pair_spec, same_tree, text_of,
};
use crate::node::Mark;

/// One document's nodes, and the text they were read from.
#[verus_verify]
pub(crate) struct Tree {
    /// The records, children and text, in bounds ([`super::arena`]).
    nodes: Nodes,
    root: Option<NodeId>,
    /// The text the document was read from, without its BOM; empty for a tree built by hand.
    pub(crate) source: String,
    /// Byte ranges of the source's lines, computed once: every error's span reads one.
    pub(crate) lines: Vec<(usize, usize)>,
    /// Each line as characters, made the first time a span reads it, so many errors on one
    /// long line (a flow mapping) read it once.
    pub(crate) line_chars: Vec<crate::node::LineCell>,
    /// At least the nodes a walk from any node of the tree meets, every alias expanded
    /// ([`Node::expansion_bound`]): the loader's cap for a loaded document; for a tree built by
    /// hand, its records plus the bounds of the subtrees grafted into it.
    pub(crate) expansion: u64,
    /// The block scalars, in the order of their nodes, each with the column of the block
    /// collection that holds it (`None` for the root): what an indentation indicator counts from.
    pub(crate) blocks: Vec<(NodeId, Option<u32>)>,
}

#[verus_verify]
impl Tree {
    /// The tree's expansion bound.
    pub(crate) fn expansion(&self) -> u64 {
        self.expansion
    }

    /// Adds `more` to the tree's expansion bound.
    #[verus_spec(
        ensures
            final(self).buf() == old(self).buf(),
            final(self).root_id() == old(self).root_id(),
    )]
    pub(crate) fn expands_by(&mut self, more: u64) {
        proof! {
            use_type_invariant(&*self);
        }
        self.expansion = self.expansion.saturating_add(more);
    }

    /// The tree of `nodes`, without a source, rooted at `root`, one of them.
    #[verus_spec(r =>
        requires
            root matches Some(id) ==> (id as int) < nodes.recs().len(),
        ensures
            r.buf() == nodes.buf(),
            r.root_id() == root,
    )]
    pub(crate) fn new(nodes: Nodes, root: Option<NodeId>) -> Self {
        Tree {
            expansion: nodes.len() as u64,
            nodes,
            root,
            source: String::new(),
            lines: Vec::new(),
            line_chars: Vec::new(),
            blocks: Vec::new(),
        }
    }

    /// The root's handle; `None` for a document with no node.
    #[expect(clippy::manual_map, reason = "Verus reasons about the `match`")]
    #[verus_spec(r =>
        ensures
            r is Some == (tree.root_id() is Some),
            r matches Some(node) ==> node.reads(tree.buf()) && Some(node.at()) == tree.root_id(),
    )]
    pub(crate) fn root_node(tree: &Arc<Tree>) -> Option<Node<'_>> {
        proof! {
            use_type_invariant(&**tree);
        }
        match tree.root {
            Some(id) => Some(Node { tree, id }),
            None => None,
        }
    }

    /// The nodes.
    #[verus_spec(r => ensures r.buf() == self.buf())]
    pub(crate) fn nodes(&self) -> &Nodes {
        &self.nodes
    }
}

/// A borrowed handle on one node: `Copy`, tied to the tree it reads.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Node<'a> {
    tree: &'a Arc<Tree>,
    id: NodeId,
}

/// A node and the tree that holds it, owned: `Clone` is one reference-count increment, and the
/// handle is `Send + Sync`. It keeps its whole document alive (nodes, text and source).
#[verus_verify]
pub struct NodeRef {
    tree: Arc<Tree>,
    id: NodeId,
}

/// A key and its value in a mapping.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Entry<'a> {
    /// The key node, a scalar.
    pub key: Node<'a>,
    /// The value node.
    pub value: Node<'a>,
}

/// The items of a sequence, in order.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Items<'a> {
    tree: &'a Arc<Tree>,
    ids: &'a [NodeId],
}

/// The entries of a mapping, in the document's order.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Entries<'a> {
    tree: &'a Arc<Tree>,
    /// Each key and its value.
    ids: &'a [[NodeId; 2]],
}

/// The iterator of [`Items`].
#[verus_verify]
pub struct ItemsIter<'a> {
    tree: &'a Arc<Tree>,
    /// The ids not read yet.
    ids: &'a [NodeId],
}

/// The iterator of [`Entries`].
#[verus_verify]
pub struct EntriesIter<'a> {
    tree: &'a Arc<Tree>,
    /// The pairs not read yet.
    ids: &'a [[NodeId; 2]],
}

/// A mapping's children, two by two. Trusted (docs/internal/proofs.md): `as_chunks` gives each
/// whole pair in order, as `slice` documents.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.len() == ids@.len() / 2,
        forall|k: int|
            0 <= k < r@.len() ==> (#[trigger] r@[k])@[0] == ids@[2 * k] && r@[k]@[1] == ids@[2 * k + 1],
)]
fn pairs(ids: &[NodeId]) -> &[[NodeId; 2]] {
    ids.as_chunks::<2>().0
}

#[verus_verify]
impl<'a> Node<'a> {
    /// The node's index in its tree: what a per-document cache keys a node by.
    #[verus_spec(r => ensures r == self.at())]
    pub(crate) fn id(self) -> NodeId {
        self.id
    }

    /// The tree the node is in.
    #[verus_spec(r => ensures r.buf() == self.buf())]
    pub(crate) fn tree(self) -> &'a Arc<Tree> {
        self.tree
    }

    /// The node's record.
    #[verus_spec(r => ensures *r == self.record())]
    pub(crate) fn rec(self) -> &'a Rec {
        proof! {
            use_type_invariant(&self);
        }
        let tree: &'a Tree = self.tree;
        tree.nodes.rec(self.id)
    }

    /// The items, for a sequence.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some == (kind_of(self.record().meta) == SEQ),
            r matches Some(items) ==> items.buf() == self.buf() && items.ids() == children_of(
                self.buf(),
                self.at(),
            ),
    )]
    pub fn items(self) -> Option<Items<'a>> {
        proof! {
            use_type_invariant(&self);
        }
        let tree: &'a Tree = self.tree;
        if tree.nodes.rec(self.id).meta & KIND_MASK != SEQ {
            return None;
        }
        let ids = tree.nodes.children(self.id);
        proof! {
            assert(ids@ =~= children_of(self.buf(), self.at()));
        }
        Some(Items {
            tree: self.tree,
            ids,
        })
    }

    /// The entries, for a mapping.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some == (kind_of(self.record().meta) == MAP),
            r matches Some(entries) ==> entries.buf() == self.buf() && flat(entries.ids())
                == children_of(self.buf(), self.at()),
    )]
    pub fn entries(self) -> Option<Entries<'a>> {
        proof! {
            use_type_invariant(&self);
        }
        let tree: &'a Tree = self.tree;
        if tree.nodes.rec(self.id).meta & KIND_MASK != MAP {
            return None;
        }
        let kids = tree.nodes.children(self.id);
        let ids = pairs(kids);
        proof! {
            assert(kids@ =~= children_of(self.buf(), self.at()));
            assert forall|k: int| 0 <= k < kids@.len() implies #[trigger] flat(ids@)[k] == kids@[k] by {
                assert(ids@[k / 2]@[k % 2] == kids@[k]);
            }
            assert(flat(ids@) =~= kids@);
        }
        Some(Entries {
            tree: self.tree,
            ids,
        })
    }

    /// The text of a string or a date-time.
    #[verus_spec(r =>
        ensures
            r is Some == is_text(kind_of(self.record().meta)),
            r matches Some(text) ==> text.spec_bytes() == text_of(
                self.buf().bytes,
                self.record().payload,
            ),
    )]
    pub(crate) fn string(self) -> Option<&'a str> {
        proof! {
            use_type_invariant(&self);
        }
        let tree: &'a Tree = self.tree;
        let kind = tree.nodes.rec(self.id).meta & KIND_MASK;
        if kind == STR || kind == DATETIME {
            Some(tree.nodes.str_of(self.id))
        } else {
            None
        }
    }

    /// A plain scalar that YAML resolves to null, a boolean or a number, as written (`1.50`,
    /// `True`, `~`, `0x1f`): what a consumer that reads scalars as text, such as Falco,
    /// receives. `None` for a string, a collection and a node no YAML text wrote.
    #[must_use]
    pub fn text(self) -> Option<&'a str> {
        proof! {
            use_type_invariant(&self);
        }
        let tree: &'a Tree = self.tree;
        tree.nodes.written_of(self.id)
    }

    /// An owning handle on this node: it keeps the whole document alive.
    #[must_use]
    #[verus_spec(r => ensures r.buf() == self.buf(), r.at() == self.at())]
    pub fn to_ref(self) -> NodeRef {
        proof! {
            use_type_invariant(&self);
        }
        NodeRef {
            tree: Arc::clone(self.tree),
            id: self.id,
        }
    }
}

#[verus_verify]
impl NodeRef {
    /// The root of `tree`; `None` for a tree with no node.
    #[expect(clippy::manual_map, reason = "Verus reasons about the `match`")]
    #[verus_spec(r =>
        ensures
            r is Some == (tree.root_id() is Some),
            r matches Some(node) ==> node.buf() == tree.buf() && Some(node.at()) == tree.root_id(),
    )]
    pub(crate) fn root_of(tree: Tree) -> Option<Self> {
        proof! {
            use_type_invariant(&tree);
        }
        match tree.root {
            Some(id) => Some(NodeRef {
                tree: Arc::new(tree),
                id,
            }),
            None => None,
        }
    }

    /// A null node at `mark`, alone in its tree: what a missing document reads as.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.buf().recs.len() == 1,
            r.at() == 0,
            kind_of(r.buf().recs[0].meta) == NULL,
    )]
    pub fn null_at(mark: Mark) -> Self {
        let mut writer = Writer::new();
        // The first record of a writer always fits: the fallback is never taken.
        let id = writer.bits(Bits::Null, mark, mark, None).unwrap_or(0);
        NodeRef {
            tree: Arc::new(Tree::new(writer.into_nodes(), Some(id))),
            id,
        }
    }

    /// The node, borrowed.
    #[must_use]
    #[verus_spec(r => ensures r.buf() == self.buf(), r.at() == self.at())]
    pub fn node(&self) -> Node<'_> {
        proof! {
            use_type_invariant(self);
        }
        Node {
            tree: &self.tree,
            id: self.id,
        }
    }

    /// The nodes alone, without a source, rooted at this one.
    #[expect(
        clippy::assigning_clones,
        reason = "`vstd` specifies `clone`, not `clone_from`"
    )]
    #[verus_spec(r => ensures r.buf() == self.buf(), r.root_id() == Some(self.at()))]
    pub(crate) fn alone(&self) -> Tree {
        proof! {
            use_type_invariant(self);
        }
        let mut tree = Tree::new(self.tree.nodes.duplicate(), Some(self.id));
        tree.expansion = self.tree.expansion;
        tree.blocks = self.tree.blocks.clone();
        tree
    }
}

#[verus_verify]
impl<'a> Items<'a> {
    /// The items of no node, of `tree`.
    pub(super) fn none(tree: &'a Arc<Tree>) -> Self {
        Items { tree, ids: &[] }
    }

    /// How many items.
    #[must_use]
    #[verus_spec(r => ensures r == self.ids().len())]
    pub fn len(self) -> usize {
        self.ids.len()
    }

    /// The item at `index`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some == (index < self.ids().len()),
            r matches Some(node) ==> node.reads(self.buf()) && node.at() == self.ids()[index as int],
    )]
    pub fn get(self, index: usize) -> Option<Node<'a>> {
        proof! {
            use_type_invariant(&self);
        }
        if index < self.ids.len() {
            Some(Node {
                tree: self.tree,
                id: self.ids[index],
            })
        } else {
            None
        }
    }

    /// An iterator over the items.
    #[verus_spec(r => ensures r.buf() == self.buf(), r.left() == self.ids())]
    pub(super) fn walk(self) -> ItemsIter<'a> {
        proof! {
            use_type_invariant(&self);
        }
        ItemsIter {
            tree: self.tree,
            ids: self.ids,
        }
    }
}

#[verus_verify]
impl<'a> ItemsIter<'a> {
    /// The next item from the front.
    #[verus_spec(r =>
        ensures
            final(self).buf() == old(self).buf(),
            r is None ==> old(self).left().len() == 0 && final(self).left() == old(self).left(),
            r matches Some(node) ==> {
                &&& old(self).left().len() > 0
                &&& node.reads(old(self).buf())
                &&& node.at() == old(self).left().first()
                &&& final(self).left() == old(self).left().drop_first()
            },
    )]
    pub(super) fn front(&mut self) -> Option<Node<'a>> {
        proof! {
            use_type_invariant(&*self);
        }
        proof_decl! { let ghost before = self.left(); }
        if self.ids.is_empty() {
            return None;
        }
        let tree = self.tree;
        let (first, rest) = self.ids.split_at(1);
        let id = first[0];
        proof! {
            assert(id == before.first());
            assert(rest@ =~= before.drop_first());
        }
        self.ids = rest;
        Some(Node { tree, id })
    }

    /// The next item from the back.
    #[verus_spec(r =>
        ensures
            final(self).buf() == old(self).buf(),
            r is None ==> old(self).left().len() == 0 && final(self).left() == old(self).left(),
            r matches Some(node) ==> {
                &&& old(self).left().len() > 0
                &&& node.reads(old(self).buf())
                &&& node.at() == old(self).left().last()
                &&& final(self).left() == old(self).left().drop_last()
            },
    )]
    pub(super) fn back(&mut self) -> Option<Node<'a>> {
        proof! {
            use_type_invariant(&*self);
        }
        proof_decl! { let ghost before = self.left(); }
        if self.ids.is_empty() {
            return None;
        }
        let tree = self.tree;
        let (rest, last) = self.ids.split_at(self.ids.len() - 1);
        let id = last[0];
        proof! {
            assert(id == before.last());
            assert(rest@ =~= before.drop_last());
        }
        self.ids = rest;
        Some(Node { tree, id })
    }

    /// How many are left.
    #[verus_spec(r => ensures r == self.left().len())]
    pub(super) fn count_left(&self) -> usize {
        self.ids.len()
    }
}

#[verus_verify]
impl<'a> Entries<'a> {
    /// The entries of no node, of `tree`.
    pub(super) fn none(tree: &'a Arc<Tree>) -> Self {
        Entries { tree, ids: &[] }
    }

    /// How many entries.
    #[must_use]
    #[verus_spec(r => ensures r == self.ids().len())]
    pub fn len(self) -> usize {
        self.ids.len()
    }

    /// The entry at `index`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some == (index < self.ids().len()),
            r matches Some(entry) ==> entry.is(self.buf(), self.ids()[index as int]),
    )]
    pub fn get(self, index: usize) -> Option<Entry<'a>> {
        proof! {
            use_type_invariant(&self);
        }
        if index < self.ids.len() {
            let pair = &self.ids[index];
            proof! {
                assert(pair_in(self.buf(), *pair));
            }
            Some(Entry {
                key: Node {
                    tree: self.tree,
                    id: pair[0],
                },
                value: Node {
                    tree: self.tree,
                    id: pair[1],
                },
            })
        } else {
            None
        }
    }

    /// An iterator over the entries.
    #[verus_spec(r => ensures r.buf() == self.buf(), r.left() == self.ids())]
    pub(super) fn walk(self) -> EntriesIter<'a> {
        proof! {
            use_type_invariant(&self);
        }
        EntriesIter {
            tree: self.tree,
            ids: self.ids,
        }
    }
}

#[verus_verify]
impl<'a> EntriesIter<'a> {
    /// The next entry from the front.
    #[verus_spec(r =>
        ensures
            final(self).buf() == old(self).buf(),
            r is None ==> old(self).left().len() == 0 && final(self).left() == old(self).left(),
            r matches Some(entry) ==> {
                &&& old(self).left().len() > 0
                &&& entry.is(old(self).buf(), old(self).left().first())
                &&& final(self).left() == old(self).left().drop_first()
            },
    )]
    pub(super) fn front(&mut self) -> Option<Entry<'a>> {
        proof! {
            use_type_invariant(&*self);
        }
        proof_decl! { let ghost before = self.left(); }
        if self.ids.is_empty() {
            return None;
        }
        let tree = self.tree;
        let (first, rest) = self.ids.split_at(1);
        let pair = &first[0];
        proof! {
            assert(*pair == before.first());
            assert(pair_in(self.buf(), before.first()));
            assert(rest@ =~= before.drop_first());
        }
        self.ids = rest;
        Some(Entry {
            key: Node { tree, id: pair[0] },
            value: Node { tree, id: pair[1] },
        })
    }

    /// The next entry from the back.
    #[verus_spec(r =>
        ensures
            final(self).buf() == old(self).buf(),
            r is None ==> old(self).left().len() == 0 && final(self).left() == old(self).left(),
            r matches Some(entry) ==> {
                &&& old(self).left().len() > 0
                &&& entry.is(old(self).buf(), old(self).left().last())
                &&& final(self).left() == old(self).left().drop_last()
            },
    )]
    pub(super) fn back(&mut self) -> Option<Entry<'a>> {
        proof! {
            use_type_invariant(&*self);
        }
        proof_decl! { let ghost before = self.left(); }
        if self.ids.is_empty() {
            return None;
        }
        let tree = self.tree;
        let (rest, last) = self.ids.split_at(self.ids.len() - 1);
        let pair = &last[0];
        proof! {
            assert(*pair == before.last());
            assert(pair_in(self.buf(), before.last()));
            assert(rest@ =~= before.drop_last());
        }
        self.ids = rest;
        Some(Entry {
            key: Node { tree, id: pair[0] },
            value: Node { tree, id: pair[1] },
        })
    }

    /// How many are left.
    #[verus_spec(r => ensures r == self.left().len())]
    pub(super) fn count_left(&self) -> usize {
        self.ids.len()
    }
}

// By hand, so that the proof sees the id go with its own tree.
#[verus_verify]
impl Clone for NodeRef {
    #[verus_spec(r => ensures r.buf() == self.buf(), r.at() == self.at())]
    fn clone(&self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        NodeRef {
            tree: Arc::clone(&self.tree),
            id: self.id,
        }
    }
}

#[verus_verify]
impl Clone for ItemsIter<'_> {
    #[verus_spec(r => ensures r.buf() == self.buf(), r.left() == self.left())]
    fn clone(&self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        ItemsIter {
            tree: self.tree,
            ids: self.ids,
        }
    }
}

#[verus_verify]
impl Clone for EntriesIter<'_> {
    #[verus_spec(r => ensures r.buf() == self.buf(), r.left() == self.left())]
    fn clone(&self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        EntriesIter {
            tree: self.tree,
            ids: self.ids,
        }
    }
}

impl fmt::Debug for Tree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tree")
            .field("nodes", &self.nodes.len())
            .field("root", &self.root)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
impl NodeRef {
    /// The tree the node is in.
    pub(crate) fn tree(&self) -> &Tree {
        &self.tree
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

broadcast use Writer::lemma_wf;

/// The children of the collection `id` of the buffers `b`: a sequence's items, or a mapping's
/// keys and values alternating.
pub open spec fn children_of(b: Buf, id: NodeId) -> Seq<NodeId> {
    let rec = b.recs[id as int];
    Seq::new(child_count(rec), |k: int| b.kids[pair_spec(rec.payload).0 + k])
}

/// The ids of a mapping's entries, keys and values alternating.
pub open spec fn flat(ids: Seq<[NodeId; 2]>) -> Seq<NodeId> {
    Seq::new(2 * ids.len(), |k: int| ids[k / 2]@[k % 2])
}

/// Both ids are records of `b`.
pub open spec fn pair_in(b: Buf, pair: [NodeId; 2]) -> bool {
    (pair@[0] as int) < b.recs.len() && (pair@[1] as int) < b.recs.len()
}

impl Tree {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.root matches Some(id) ==> (id as int) < self.nodes.buf().recs.len()
    }

    /// The buffers of its nodes.
    pub closed spec fn buf(&self) -> Buf {
        self.nodes.buf()
    }

    /// The root's id.
    pub closed spec fn root_id(&self) -> Option<NodeId> {
        self.root
    }
}

#[expect(clippy::elidable_lifetime_names, reason = "Verus wants a type invariant's lifetime named")]
impl<'a> Node<'a> {
    /// The id is one of its tree's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        (self.id as int) < self.tree.nodes.buf().recs.len()
    }

    /// The buffers of the tree it reads.
    pub closed spec fn buf(&self) -> Buf {
        self.tree.nodes.buf()
    }

    /// Its id.
    pub closed spec fn at(&self) -> NodeId {
        self.id
    }

    /// Its record.
    pub open spec fn record(&self) -> Rec {
        self.buf().recs[self.at() as int]
    }

    /// Its id is one of its tree's.
    pub(crate) proof fn lemma_in_its_tree(tracked self)
        ensures
            (self.at() as int) < self.buf().recs.len(),
    {
        use_type_invariant(&self);
    }

    /// It reads the same subtree as itself.
    pub(crate) proof fn lemma_same_as_itself(tracked self)
        ensures
            same_tree(self.buf(), self.at(), self.buf(), self.at()),
    {
        use_type_invariant(&self);
        self.tree.nodes.lemma_wf();
        lemma_same_tree_refl(self.buf(), self.at());
    }

    /// It reads the buffers `b`, at one of their records.
    pub open spec fn reads(&self, b: Buf) -> bool {
        self.buf() == b && (self.at() as int) < b.recs.len()
    }
}

impl NodeRef {
    /// The id is one of its tree's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        (self.id as int) < self.tree.nodes.buf().recs.len()
    }

    /// The buffers of the tree it reads.
    pub closed spec fn buf(&self) -> Buf {
        self.tree.nodes.buf()
    }

    /// Its id.
    pub closed spec fn at(&self) -> NodeId {
        self.id
    }
}

impl Entry<'_> {
    /// It is the key and the value `pair` names in the buffers `b`.
    pub open spec fn is(&self, b: Buf, pair: [NodeId; 2]) -> bool {
        &&& self.key.reads(b)
        &&& self.value.reads(b)
        &&& self.key.at() == pair@[0]
        &&& self.value.at() == pair@[1]
    }
}

#[expect(clippy::elidable_lifetime_names, reason = "Verus wants a type invariant's lifetime named")]
impl<'a> Items<'a> {
    /// Every id is one of its tree's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        forall|k: int|
            0 <= k < self.ids@.len() ==> (#[trigger] self.ids@[k] as int)
                < self.tree.nodes.buf().recs.len()
    }

    /// The buffers of the tree it reads.
    pub closed spec fn buf(&self) -> Buf {
        self.tree.nodes.buf()
    }

    /// The ids of the items.
    pub closed spec fn ids(&self) -> Seq<NodeId> {
        self.ids@
    }
}

#[expect(clippy::elidable_lifetime_names, reason = "Verus wants a type invariant's lifetime named")]
impl<'a> Entries<'a> {
    /// Every id is one of its tree's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        forall|k: int|
            0 <= k < self.ids@.len() ==> pair_in(self.tree.nodes.buf(), #[trigger] self.ids@[k])
    }

    /// The buffers of the tree it reads.
    pub closed spec fn buf(&self) -> Buf {
        self.tree.nodes.buf()
    }

    /// The ids of each key and its value.
    pub closed spec fn ids(&self) -> Seq<[NodeId; 2]> {
        self.ids@
    }
}

#[expect(clippy::elidable_lifetime_names, reason = "Verus wants a type invariant's lifetime named")]
impl<'a> ItemsIter<'a> {
    /// Every id left is one of its tree's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        forall|k: int|
            0 <= k < self.left().len() ==> (#[trigger] self.left()[k] as int)
                < self.tree.nodes.buf().recs.len()
    }

    /// The buffers of the tree it reads.
    pub closed spec fn buf(&self) -> Buf {
        self.tree.nodes.buf()
    }

    /// The ids left.
    pub closed spec fn left(&self) -> Seq<NodeId> {
        self.ids@
    }
}

#[expect(clippy::elidable_lifetime_names, reason = "Verus wants a type invariant's lifetime named")]
impl<'a> EntriesIter<'a> {
    /// Every id left is one of its tree's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        forall|k: int|
            0 <= k < self.left().len() ==> pair_in(self.tree.nodes.buf(), #[trigger] self.left()[k])
    }

    /// The buffers of the tree it reads.
    pub closed spec fn buf(&self) -> Buf {
        self.tree.nodes.buf()
    }

    /// The ids left.
    pub closed spec fn left(&self) -> Seq<[NodeId; 2]> {
        self.ids@
    }
}

} // verus!
