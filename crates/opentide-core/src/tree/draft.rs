//! What [`super::Builder`] holds: the writer, the collections open and the tables of the subtrees
//! grafted. Proved with Verus (#4807, `.agents/skills/verus/SKILL.md`):
//!
//! - every method keeps the draft well formed (`Draft::wf`), which a new one is, so the writer is
//!   given only ids it wrote and [`Draft::finish`] hands out a root that is one of the tree's;
//! - **a graft copies its subtree exactly** ([`Draft::graft`], `same_tree`): each node's kind,
//!   value, marks and written text, and each collection's children, in order. A tree grafted from
//!   before is found by its address, and its table is that tree's copies (`Draft::wf`), however
//!   much was written since, so a node an alias shares is copied once (`Writer::copy`'s
//!   `memo_rel`) and its copy is never another tree's node;
//! - [`detach`] gives the same subtree as the node it is given.
//!
//! [`super::Builder`] calls these methods and nothing else. A normal build erases the specs and
//! proofs.

use std::sync::Arc;

use vstd::prelude::*;

use super::BuildError;
use super::arena::{Bits, NodeId, Overflow, Writer};
#[cfg(verus_keep_ghost)]
use super::arena::{
    Buf, is_collection, kind_of, lemma_memo_grows, lemma_same_tree_grows, memo_below, memo_same,
    same_tree,
};
use super::handle::{Node, NodeRef, Tree};
use crate::node::Mark;

/// A sequence or a mapping being built: where it starts and where its children start on the
/// writer's stack.
#[verus_verify]
struct Open {
    map: bool,
    start: Mark,
    base: usize,
}

/// The copies of the shared nodes of one tree grafted from ([`Writer::copy`]). The tree is kept
/// alive and found by its address: no other tree can take it while the draft lives, which would
/// make its table answer for the wrong node.
#[verus_verify]
struct Table {
    tree: Arc<Tree>,
    copies: Vec<Option<NodeId>>,
}

/// A tree being built by hand.
#[verus_verify]
pub(super) struct Draft {
    writer: Writer,
    open: Vec<Open>,
    root: Option<NodeId>,
    error: Option<BuildError>,
    mark: Mark,
    /// A table for each tree grafted from that had a shared node, so a DAG stays a DAG.
    /// shortcut: found by a linear scan of the trees with aliases; index by address if a builder
    /// grafts from thousands of such trees.
    tables: Vec<Table>,
    /// The expansion bounds of the subtrees grafted so far, each counted per graft: added to
    /// the records written for the tree's [`Node::expansion_bound`].
    grafted: u64,
}

/// A copy of the subtree of `node`, in a tree of its own.
///
/// Proved: the node returned reads the same subtree.
#[verus_spec(r => ensures same_tree(node.buf(), node.at(), r.buf(), r.at()))]
pub(super) fn detach(node: Node<'_>) -> NodeRef {
    let mut draft = Draft::new(Mark::default());
    draft.graft(node);
    proof! {
        node.lemma_same_as_itself();
    }
    match draft.finish() {
        Ok(copied) => copied,
        // A subtree of a tree within the arena's limits is within them too: the copy cannot
        // fail, and if it did, the shared handle is the same node.
        Err(_) => node.to_ref(),
    }
}

#[verus_verify]
impl Draft {
    /// Nothing written, at `mark`.
    #[verus_spec(r => ensures r.wf(), r.is_new())]
    pub(super) fn new(mark: Mark) -> Self {
        Draft {
            writer: Writer::new(),
            open: Vec::new(),
            root: None,
            error: None,
            mark,
            tables: Vec::new(),
            grafted: 0,
        }
    }

    /// Where the nodes made next are.
    pub(super) fn mark(&self) -> Mark {
        self.mark
    }

    /// Sets where the nodes made next are.
    #[verus_spec(requires old(self).wf(), ensures final(self).wf())]
    pub(super) fn at(&mut self, mark: Mark) {
        self.mark = mark;
    }

    /// A scalar that is not text, with its written text.
    #[verus_spec(requires old(self).wf(), ensures final(self).wf())]
    pub(super) fn bits(&mut self, bits: Bits, start: Mark, end: Mark, written: Option<&str>) {
        proof_decl! { let ghost before = self.writer.buf(); }
        let range = match written {
            Some(written) => match self.writer.push_text(written) {
                Ok(range) => Some(range),
                Err(overflow) => {
                    proof! { lemma_tables_grow(self.tables@, before, self.writer.buf()); }
                    return self.made(Err(overflow));
                }
            },
            None => None,
        };
        proof_decl! { let ghost mid = self.writer.buf(); }
        let made = self.writer.bits(bits, start, end, range);
        proof! {
            lemma_tables_grow(self.tables@, before, mid);
            lemma_tables_grow(self.tables@, mid, self.writer.buf());
        }
        self.made(made);
    }

    /// A string, or with `datetime` a date-time, with its written text.
    #[verus_spec(requires old(self).wf(), ensures final(self).wf())]
    pub(super) fn text(
        &mut self,
        text: &str,
        datetime: bool,
        start: Mark,
        end: Mark,
        written: Option<&str>,
    ) {
        proof_decl! { let ghost before = self.writer.buf(); }
        let range = match written {
            Some(written) => match self.writer.push_text(written) {
                Ok(range) => Some(range),
                Err(overflow) => {
                    proof! { lemma_tables_grow(self.tables@, before, self.writer.buf()); }
                    return self.made(Err(overflow));
                }
            },
            None => None,
        };
        proof_decl! { let ghost mid = self.writer.buf(); }
        proof! { lemma_tables_grow(self.tables@, before, mid); }
        let made = match self.writer.push_text(text) {
            Ok(held) => {
                proof_decl! { let ghost late = self.writer.buf(); }
                proof! { lemma_tables_grow(self.tables@, mid, late); }
                let made = self.writer.text_node(datetime, held, start, end, range);
                proof! { lemma_tables_grow(self.tables@, late, self.writer.buf()); }
                made
            }
            Err(overflow) => {
                proof! { lemma_tables_grow(self.tables@, mid, self.writer.buf()); }
                Err(overflow)
            }
        };
        self.made(made);
    }

    /// The subtree of `node`, of any tree, copied as the next node.
    ///
    /// Proved: unless the draft fails, the node made reads the same subtree as `node`.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).failed() || exists|c: NodeId| #[trigger]
                final(self).last_is(c) && same_tree(node.buf(), node.at(), final(self).buf(), c),
            old(self).is_new() ==> final(self).none_open(),
    )]
    pub(super) fn graft(&mut self, node: Node<'_>) {
        proof! {
            node.lemma_in_its_tree();
        }
        let tree = node.tree();
        let mut table = self.take_table(tree);
        proof_decl! { let ghost before = self.writer.buf(); }
        let made = self.writer.copy(tree.nodes(), node.id(), &mut table);
        proof! {
            lemma_tables_grow(self.tables@, before, self.writer.buf());
        }
        // A tree with a shared node to copy is kept, with its table.
        if !table.is_empty() {
            self.tables.push(Table {
                tree: Arc::clone(tree),
                copies: table,
            });
        }
        // The copy expands to what the subtree did, at most its tree's bound, whether its nodes
        // are new or memoised.
        self.grafted = self.grafted.saturating_add(tree.expansion());
        self.made(made);
    }

    /// The copies made of `tree`'s shared nodes, taken out of the draft; empty when there are
    /// none.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_but_tables(old(self)),
            table_wf(r@, tree.buf(), final(self).buf()),
    )]
    fn take_table(&mut self, tree: &Arc<Tree>) -> Vec<Option<NodeId>> {
        let mut at = self.tables.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= self.tables@.len(),
                *self == *old(self),
                self.wf(),
            decreases at,
        ))]
        while at > 0 {
            at -= 1;
            if Arc::ptr_eq(&self.tables[at].tree, tree) {
                proof! {
                    assert(table_of(self.tables@[at as int], self.writer.buf()));
                }
                return self.tables.swap_remove(at).copies;
            }
        }
        Vec::new()
    }

    /// Opens a sequence or, with `map`, a mapping.
    #[verus_spec(requires old(self).wf(), ensures final(self).wf())]
    pub(super) fn open(&mut self, map: bool) {
        let base = self.writer.begin();
        self.open.push(Open {
            map,
            start: self.mark,
            base,
        });
    }

    /// Closes the collection opened last, at the current position.
    #[verus_spec(requires old(self).wf(), ensures final(self).wf())]
    pub(super) fn end(&mut self) {
        let Some(open) = self.open.pop() else {
            self.fail(BuildError::NothingOpen);
            return;
        };
        proof_decl! { let ghost before = self.writer.buf(); }
        if open.map && self.writer.pending(open.base) % 2 == 1 {
            self.fail(BuildError::KeyWithoutValue);
            // The key goes, so the mapping keeps whole entries.
            self.writer.pop_child();
        }
        proof_decl! { let ghost mid = self.writer.buf(); }
        let made = self
            .writer
            .close(open.map, open.base, open.start, self.mark);
        proof! {
            lemma_tables_grow(self.tables@, before, mid);
            lemma_tables_grow(self.tables@, mid, self.writer.buf());
        }
        self.made(made);
    }

    /// The tree built.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Ok(root) ==> {
                &&& !self.failed()
                &&& self.none_open()
                &&& root.buf() == self.buf()
                &&& self.root_is(root.at())
            },
    )]
    pub(super) fn finish(self) -> Result<NodeRef, BuildError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if !self.open.is_empty() {
            return Err(BuildError::Unfinished);
        }
        if self.root.is_none() {
            return Err(BuildError::Empty);
        }
        let root = self.root;
        let mut tree = Tree::new(self.writer.into_nodes(), root);
        tree.expands_by(self.grafted);
        match NodeRef::root_of(tree) {
            Some(root) => Ok(root),
            None => Err(BuildError::Empty),
        }
    }

    /// Keeps the first misuse.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).failed(),
            final(self).same_but_error(old(self)),
    )]
    fn fail(&mut self, error: BuildError) {
        if self.error.is_none() {
            self.error = Some(error);
        }
    }

    /// The node made is the next child of the collection open, or the root.
    #[expect(clippy::manual_is_multiple_of, reason = "Verus reasons about `%`")]
    #[verus_spec(
        requires
            old(self).wf(),
            made matches Ok(id) ==> (id as int) < old(self).buf().recs.len(),
        ensures
            final(self).wf(),
            final(self).buf() == old(self).buf(),
            final(self).none_open() == old(self).none_open(),
            final(self).failed() || (made matches Ok(id) && final(self).last_is(id)),
    )]
    fn made(&mut self, made: Result<NodeId, Overflow>) {
        let Ok(id) = made else {
            self.fail(BuildError::TooLarge);
            return;
        };
        let held = self.open.len();
        if held == 0 {
            if self.root.is_some() {
                self.fail(BuildError::SecondRoot);
            } else {
                self.root = Some(id);
            }
            return;
        }
        let map = self.open[held - 1].map;
        let base = self.open[held - 1].base;
        let is_key = map && self.writer.pending(base) % 2 == 0;
        if is_key && self.writer.holds_children(id) {
            self.fail(BuildError::KeyNotScalar);
        } else {
            self.writer.push_child(id);
        }
    }
}

#[cfg(test)]
impl Draft {
    /// The length of each table kept.
    pub(super) fn table_sizes(&self) -> Vec<usize> {
        self.tables.iter().map(|t| t.copies.len()).collect()
    }
}

impl Default for Draft {
    fn default() -> Self {
        Self::new(Mark::default())
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

broadcast use Writer::lemma_wf;

/// `copies` is empty, or an entry for each node of the tree `s`: the copy in `w` of a shared
/// node already copied.
pub(super) open spec fn table_wf(copies: Seq<Option<NodeId>>, s: Buf, w: Buf) -> bool {
    &&& copies.len() == 0 || copies.len() == s.recs.len()
    &&& memo_same(copies, s, w)
    &&& memo_below(copies, w.recs.len())
}

/// `table` holds copies of its own tree's nodes, in `w`.
spec fn table_of(table: Table, w: Buf) -> bool {
    table_wf(table.copies@, table.tree.buf(), w)
}

/// Every table still answers for its tree after the writer writes more.
proof fn lemma_tables_grow(tables: Seq<Table>, wa: Buf, wb: Buf)
    requires
        wa.wf(),
        wa.grows_to(wb),
        forall|i: int| 0 <= i < tables.len() ==> table_of(#[trigger] tables[i], wa),
    ensures
        forall|i: int| 0 <= i < tables.len() ==> table_of(#[trigger] tables[i], wb),
{
    assert forall|i: int| 0 <= i < tables.len() implies table_of(#[trigger] tables[i], wb) by {
        assert(table_of(tables[i], wa));
        lemma_memo_grows(tables[i].copies@, tables[i].tree.buf(), wa, wb);
    }
}

impl Draft {
    /// The writer is well formed, the root is one of its nodes, and each table holds copies of
    /// its own tree's nodes.
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.writer.wf()
        &&& self.root matches Some(id) ==> (id as int) < self.writer.count()
        &&& forall|i: int|
            0 <= i < self.tables@.len() ==> table_of(#[trigger] self.tables@[i], self.writer.buf())
    }

    /// Nothing is written.
    pub(super) closed spec fn is_new(&self) -> bool {
        &&& self.open@.len() == 0
        &&& self.root is None
        &&& self.error is None
    }

    /// No collection is open.
    pub(super) closed spec fn none_open(&self) -> bool {
        self.open@.len() == 0
    }

    /// A misuse is kept: there will be no tree.
    pub(super) closed spec fn failed(&self) -> bool {
        self.error is Some
    }

    /// The buffers written so far.
    pub(super) closed spec fn buf(&self) -> Buf {
        self.writer.buf()
    }

    /// The root is `id`.
    pub(super) closed spec fn root_is(&self, id: NodeId) -> bool {
        self.root == Some(id)
    }

    /// `id` is the node made last: the root when no collection is open, else the last child of
    /// the one open.
    pub(super) closed spec fn last_is(&self, id: NodeId) -> bool {
        if self.open@.len() == 0 {
            self.root == Some(id)
        } else {
            self.writer.stack().len() > 0 && self.writer.stack().last() == id
        }
    }

    /// Only the tables differ.
    closed spec fn same_but_tables(&self, o: &Draft) -> bool {
        &&& self.writer == o.writer
        &&& self.open == o.open
        &&& self.root == o.root
        &&& self.error == o.error
        &&& self.grafted == o.grafted
    }

    /// Only the error differs.
    closed spec fn same_but_error(&self, o: &Draft) -> bool {
        &&& self.writer == o.writer
        &&& self.open == o.open
        &&& self.root == o.root
        &&& self.tables == o.tables
        &&& self.grafted == o.grafted
    }
}

} // verus!
